"""Figure of the paper: the three limit cycles of x' = y, y' = y - x^3 - 3.9 x^2 y - 2 x y^2 + 0.496 y^3.
Numerical illustration only; no proof uses it.  Run: python3 three_cycles.py"""
import os
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
A, D, E, F = 1.0, -3.9, -2.0, 0.496

def half_turn(X):
    """Solution from (X,0) until it next meets the x-axis, at (-X',0)."""
    def rhs(t, s):
        x, y = s
        return [y, A*y - x**3 + D*x*x*y + E*x*y*y + F*y**3]
    ev = lambda t, s: s[1] if t > 1e-7 else -1.0
    ev.terminal, ev.direction = True, 1
    return solve_ivp(rhs, (0, 100), [X, 0.0], method='DOP853', rtol=1e-11, atol=1e-12, events=ev, dense_output=True)

gap = lambda X: np.log(-half_turn(X).y[0, -1]/X)

def main():
    plt.rcParams.update({'font.family': 'serif', 'font.serif': ['cmr10'], 'mathtext.fontset': 'cm',
                         'axes.formatter.use_mathtext': True, 'axes.unicode_minus': False, 'font.size': 10,
                         'axes.linewidth': .6, 'axes.spines.top': False, 'axes.spines.right': False,
                         'xtick.major.width': .6, 'ytick.major.width': .6})
    col = ['#257de0', '#c8502b', '#1f8a5b']
    X = [brentq(gap, *b, xtol=1e-11) for b in ((1.1, 1.4), (1.7, 2.0), (2.45, 2.65))]
    print('amplitudes', X)
    fig, (p, q) = plt.subplots(1, 2, figsize=(6.2, 3.0), gridspec_kw=dict(width_ratios=[1.1, 1]))
    for i, x0 in enumerate(X):
        s = half_turn(x0)
        t = np.linspace(0, s.t[-1], 3000)
        x, y = s.sol(t)
        p.plot(np.r_[x, -x], np.r_[y, -y], color=col[i], lw=1.3, ls=(0, (5, 2)) if i == 1 else '-')
        m = np.argmin(y)                               # arrows: the motion is clockwise
        k = m + np.argmax(y[m:] > .5*y[m])
        for sg in (1, -1):
            p.annotate('', xy=(sg*x[k+6], sg*y[k+6]), xytext=(sg*x[k], sg*y[k]),
                       arrowprops=dict(arrowstyle='-|>,head_width=.17,head_length=.35', color=col[i], lw=0.8, shrinkA=0, shrinkB=0))
    p.plot(0, 0, '.', color='k', ms=4)
    p.text(1.02, 2.35, r'$\Gamma_1$'); p.text(1.64, 5.7, r'$\Gamma_2$'); p.text(2.42, 9.0, r'$\Gamma_3$')
    p.set(xlabel='$x$', ylabel='$y$', xlim=(-2.85, 2.95), ylim=(-12.2, 12.2))
    xs = np.linspace(1.04, 2.65, 260)
    q.axhline(0, color='.65', lw=.6)
    q.plot(xs, [gap(x) for x in xs], color='.25', lw=1.2)
    for i, x0 in enumerate(X):
        q.plot(x0, 0, 'o', color=col[i], ms=5.5, mec='w', mew=.8, zorder=5)
        q.annotate(rf'$\Gamma_{i+1}$', (x0, 0), xytext=(5, -13) if i == 1 else (5, 5), textcoords='offset points')
    q.set(xlabel='$X$', ylabel=r'$\ln(X^\prime/X)$')
    fig.tight_layout(w_pad=2)
    fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'three_cycles.pdf'))

if __name__ == '__main__':
    main()
