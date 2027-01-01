"""Explanatory diagrams of the paper (limit_cycle, two_arcs, counting).
Numerical illustrations only; no proof uses them.  Run: python3 diagrams.py"""
import os
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

HERE = os.path.dirname(os.path.abspath(__file__))
BLUE, RED, GREEN, GREY = '#257de0', '#c8502b', '#1f8a5b', '.6'
EX = (1.0, -3.9, -2.0, 0.496)                      # the example (a, d, e, f) of Theorem 1.2
TOL = dict(method='DOP853', rtol=1e-12, atol=1e-13)
plt.rcParams.update({'font.family': 'serif', 'font.serif': ['cmr10'], 'mathtext.fontset': 'cm',
                     'axes.formatter.use_mathtext': True, 'axes.unicode_minus': False, 'font.size': 10,
                     'axes.linewidth': .6, 'axes.spines.top': False, 'axes.spines.right': False,
                     'xtick.major.width': .6, 'ytick.major.width': .6})

def field(par, sign=1):
    a, d, e, f = par
    def rhs(t, s):                                 # third component: integral of the divergence
        x, y = s[:2]
        return [sign*y, sign*(a*y - x**3 + d*x*x*y + e*x*y*y + f*y**3), a + d*x*x + 2*e*x*y + 3*f*y*y]
    return rhs

def orbit(par, x0, y0, time, n=4000):
    s = solve_ivp(field(par), (0, time), [x0, y0, 0], dense_output=True, **TOL)
    return s.sol(np.linspace(0, time, n))[:2]

def arc(X, sign):
    """Orbit of (X,0), forwards (sign=1) or backwards (-1), until it meets the y-axis."""
    ev = lambda t, s: s[0]
    ev.terminal = True
    s = solve_ivp(field(EX, sign), (0, 200), [X, 0, 0], events=ev, dense_output=True, **TOL)
    assert len(s.t_events[0]) == 1
    return s

def R(X):
    p, m = arc(X, 1), arc(X, -1)
    return -p.y[1, -1], m.y[1, -1], p.y[2, -1] + m.y[2, -1]

def Delta(X):
    rp, rm, _ = R(X)
    return np.sqrt(2)*(1/rp - 1/rm)

def H(X):                                          # exp(-2H) = (d_T P_+)/(d_T P_-) at t=0, with Lemma var
    rp, rm, J = R(X)
    return -.5*(J + 3*np.log(rm/rp))

def g(t):
    a, d, e, f = EX
    L, b = -d - a/2/t, -e + 1/(2*t)
    return f + b*L/3 - 2*L**3/27 - a/2/t**2/3

def arrow(ax, x, y, k, col):
    ax.annotate('', xy=(x[k+8], y[k+8]), xytext=(x[k], y[k]),
                arrowprops=dict(arrowstyle='-|>,head_width=.17,head_length=.35', color=col, lw=.8, shrinkA=0, shrinkB=0))

def limit_cycle():
    fig, (p, q) = plt.subplots(1, 2, figsize=(6.2, 2.75), sharex=True, sharey=True)
    for X in (.7, 1.15, 1.55, 1.9):
        x, y = orbit((0, 0, 0, 0), X, 0, 7.4163/X)   # period of x''=-x^3 with amplitude X
        p.plot(x, y, color=GREY, lw=1)
        arrow(p, x, y, 600, GREY)
    par = (1, -1, 0, 0)
    x, y = orbit(par, 1, 0, 80, 40000)
    k = np.flatnonzero((y[:-1] > 0) & (y[1:] <= 0))
    for (x0, y0), time in (((.12, 0), 16), ((-1.9, 3.2), 9)):
        u, v = orbit(par, x0, y0, time)
        q.plot(u, v, color=GREY, lw=.9)
        arrow(q, u, v, 1750 if x0 > 0 else 180, GREY)
    q.plot(x[k[-2]:k[-1]+2], y[k[-2]:k[-1]+2], color=BLUE, lw=1.7)
    arrow(q, x, y, k[-2]+(k[-1]-k[-2])//4, BLUE)
    for ax in (p, q):
        ax.plot(0, 0, 'k.', ms=4)
        ax.set(xlabel='$x$', xlim=(-2.15, 2.15), ylim=(-3.9, 3.9))
    p.set(ylabel='$y$')
    fig.tight_layout(w_pad=2)
    fig.savefig(os.path.join(HERE, 'limit_cycle.pdf'))

def two_arcs():
    fig, (p, q) = plt.subplots(1, 2, figsize=(6.2, 3.1), sharex=True, sharey=True)
    for ax, X in ((p, 1.0), (q, brentq(Delta, 1.1, 1.4, xtol=1e-12))):
        ax.axhline(0, color='.75', lw=.6, zorder=0); ax.axvline(0, color='.75', lw=.6, zorder=0)
        ends = {}
        for sign, col in ((1, BLUE), (-1, RED)):
            s = arc(X, sign)
            x, y = s.sol(np.linspace(0, s.t[-1], 3000))[:2]
            ends[sign] = y[-1]
            ax.plot(x, y, color=col, lw=1.6)
            k = int(np.argmin(abs(x - .55*X)))
            arrow(ax, x[::sign], y[::sign], k if sign == 1 else 2999-k, col)
            ax.plot(0, y[-1], 'o', color=col, ms=4.5, zorder=5)
            if ax is q:
                ax.plot(-x, -y, color=GREY, lw=1.1, ls=(0, (4, 2)))
        ax.plot(X, 0, 'ko', ms=4, zorder=5)
        ax.annotate('$(X,0)$', (X, 0), xytext=(5, 4), textcoords='offset points')
        ax.annotate('$(0,-R_+)$', (0, ends[1]), xytext=(-5, -4), textcoords='offset points', ha='right')
        if ax is p:
            ax.annotate('$(0,R_-)$', (0, ends[-1]), xytext=(-5, -10), textcoords='offset points', ha='right')
            ax.plot(0, -ends[1], 'o', color=BLUE, mfc='w', ms=4.5, zorder=5)
            ax.annotate('$(0,R_+)$', (0, -ends[1]), xytext=(-5, 1), textcoords='offset points', ha='right')
        else:
            ax.annotate('$R_-=R_+$', (0, ends[-1]), xytext=(-5, 3), textcoords='offset points', ha='right')
        ax.set(xlabel='$x$', xlim=(-1.45, 1.75), ylim=(-3, 3))
    p.set(ylabel='$y$')
    fig.tight_layout(w_pad=2)
    fig.savefig(os.path.join(HERE, 'two_arcs.pdf'))

def counting():
    squash = lambda v, s: np.arcsinh(np.asarray(v)/s)   # nonlinear vertical scale, keeps signs
    t = np.geomspace(.0195, 6, 900)
    X = np.linspace(1.03, 2.83, 360)
    rg = [brentq(g, *b) for b in ((.02, .05), (.2, .3), (1, 1.5))]
    rH = [brentq(H, *b) for b in ((1.3, 1.45), (1.9, 2.1))]
    rD = [brentq(Delta, *b, xtol=1e-12) for b in ((1.1, 1.4), (1.7, 2.0), (2.45, 2.65))]
    print('zeros of g (t):', rg, '\nzeros of H (T):', [x*x/2 for x in rH], '\nzeros of Delta (T):', [x*x/2 for x in rD], 'X:', rD)
    fig, ax = plt.subplots(1, 3, figsize=(6.2, 2.2))
    ax[0].semilogx(t, squash(g(t), .3), color='.25', lw=1.3)
    ax[0].plot(rg, [0]*3, 'o', color=RED, ms=5, mec='w', mew=.8, zorder=5)
    ax[0].set(xlabel='$t$', title='$g$: three sign changes')
    ax[0].set_xticks([.1, 1]); ax[0].set_xticklabels(['$0.1$', '$1$'])
    for k, (F, sc, z, name) in enumerate(((H, .15, rH, '$H$: two zeros'), (Delta, 2e-6, rD, r'$\Delta$: three zeros')), 1):
        ax[k].plot(X**2/2, squash([F(x) for x in X], sc), color='.25', lw=1.3)
        ax[k].plot([x*x/2 for x in z], [0]*len(z), 'o', color=RED, ms=5, mec='w', mew=.8, zorder=5)
        ax[k].set(xlabel='$T$', title=name, xlim=(.4, 4.1))
    for b in ax:
        b.axhline(0, color='.65', lw=.6, zorder=0)
        b.set_yticks([0]); b.set_yticklabels(['$0$'])
        b.title.set_fontsize(10)
    fig.tight_layout(w_pad=1.5)
    fig.savefig(os.path.join(HERE, 'counting.pdf'))

if __name__ == '__main__':
    limit_cycle(); two_arcs(); counting()
