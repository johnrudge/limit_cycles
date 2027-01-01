"""Generates the certificates Gasull3/Data1.lean, Data2.lean, Data3.lean. Not part of the trust base: Lean checks
the output. Usage, from the root of the repository:
  python3 scripts/make_cert.py r tube1 1.6721734388278    .01  .01  .02 44 Gasull3/Data1.lean
  python3 scripts/make_cert.py f tube2 2.1684459503908    .001 .001 .02 44 Gasull3/Data2.lean
  python3 scripts/make_cert.py r tube3 2.1824878547474036 1e-6 5e-6 .02 44 Gasull3/Data3.lean
"""
import numpy as np, sys
from fractions import Fraction as Fr
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
REF=len(sys.argv)>1 and sys.argv[1]=='r'
# x' = x + y, y' = -6.404 x^3 - 6.412 x^2 y - 0.512 x y^2 + 0.496 y^3
c4=[Fr(-6404,1000),Fr(-6412,1000),Fr(-512,1000),Fr(496,1000)]
KA=1
if REF: c4[1]*=-1; c4[3]*=-1; KA=-1
# --- exact poly helpers (low->high)
def add(p,q): n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(n)]
def sc(k,p): return [k*x for x in p]
def mul(p,q):
    r=[Fr(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def der(p): return [i*p[i] for i in range(1,len(p))] or [Fr(0)]
def rng(p,h):
    lo=hi=p[-1]
    for c in p[-2::-1]: lo,hi=c+min(0,h*lo),c+max(0,h*hi)
    return lo,hi
def hatsP(t0):  # polys in s, t=t0+s
    t=[t0,Fr(1)]; X=add([Fr(1)],sc(-1,mul(t,t))); Y=sc(2,t); X2,Y2=mul(X,X),mul(Y,Y)
    c=add(add(sc(c4[0],mul(X2,X)),sc(c4[1],mul(X2,Y))),add(sc(c4[2],mul(X,Y2)),sc(c4[3],mul(Y2,Y))))
    L=add(sc(KA,X),Y); return t,add([Fr(1)],mul(t,t)),mul(X,L),mul(Y,c),sc(-1,mul(Y,L)),mul(X,c)
def hats(t):
    X,Y=1-t*t,2*t; c=sum(float(k)*X**(3-i)*Y**i for i,k in enumerate(c4)); return X*(KA*X+Y),Y*c,-Y*(KA*X+Y),X*c
def G(t,m):
    A,B,a,b=hats(t); return m*(4*t-4*(A*m+B)/(a*m+b))/(1+t*t)
def Gm(t,m):
    A,B,a,b=hats(t); D=a*m+b; return (4*t-4*(A*a*m*m+2*A*b*m+B*b)/D**2)/(1+t*t)
def sol(m0): return solve_ivp(lambda t,z:[G(t,z[0]),Gm(t,z[0])],(-1,1),[m0,0],method='DOP853',rtol=1e-12,atol=1e-13,dense_output=True)
def cyc(v): 
    m=1/v; f=lambda m:sol(m).y[0,-1]-m; m=brentq(f,m*(1-2e-5),m*1.0003,xtol=1e-15); return m,sol(m)
def rat(x,q): return Fr(round(x*q),q)
def herm(knots,val,slo,q):
    V=[rat(a,q) for a in val]; Sl=[rat(a,q) for a in slo]; V[-1]=V[0]  # exact closure
    out=[]
    for i in range(len(knots)-1):
        h=knots[i+1]-knots[i]; a,b,p,r=V[i],V[i+1],Sl[i],Sl[i+1]
        out.append([a,p,(3*(b-a)/h-2*p-r)/h,(2*(a-b)/h+p+r)/h**2])
    return out
def lb(p,h): return rng(p,h)[0]
def stop(t,y): return min(y[0],-(lambda h:h[2]*y[0]+h[3])(hats(t)))
stop.terminal=True
class T:
    def __init__(z,v0,delta,q=2**50):
        z.m0,z.S=cyc(v0); z.J=z.S.y[1,-1]; z.sg=1 if z.J>0 else -1; z.d=delta if isinstance(delta,tuple) else (delta,delta); z.q=q; z.cache={}; z.B=[]
        for s in(-1,1):
            delta=z.d[(s+1)//2]; f=lambda k,ret=False:solve_ivp(lambda t,y:[G(t,y[0])+k*np.exp(y[1]),Gm(t,y[0])],(-1,1),[z.m0+s*delta,0],events=stop,method='DOP853',rtol=1e-12,atol=1e-13,dense_output=True)
            g=lambda k:(lambda S:S.y[0,-1]-z.m0-s*delta if S.t[-1]==1 else s*1e3)(f(k))
            g0=g(0); a=0.; b=-g0*1e-3
            while g(b)*g0>0: a,b=b,b*2
            k=brentq(g,a,b,xtol=1e-15); z.B.append((k,f(k)))
        z.ks=[b[0] for b in z.B]
    def knot(z,t):
        if t not in z.cache:
            f=float(t); r=[]
            for s,(k,S) in zip((-1,1),z.B):
                m,l=S.sol(f) if t!=1 else (z.m0+s*z.d[(s+1)//2],S.y[1,-1])
                e=1e-20; gt=G(complex(f,e),m).imag/e; mp=G(f,m)+k*np.exp(l)
                r.append((rat(m,z.q),rat(mp,z.q),rat(gt+Gm(f,m)*(mp+k*np.exp(l)),z.q)))
            z.cache[t]=r
        return z.cache[t]
    def piece(z,t0,h):
        out=[]
        for (a,p,x),(b,r,y) in zip(z.knot(t0),z.knot(t0+h)):
            P,R,X,Y=p*h,r*h,x*h*h/2,y*h*h/2; d=b-a
            c=[a,P,X,10*d-6*P-4*R-3*X+Y,-15*d+8*P+7*R+3*X-2*Y,6*d-3*P-3*R-X+Y]
            out.append([c[i]/h**i for i in range(6)])
        lo,hi=out; sg=z.sg; t,St,A,B,a,b=hatsP(t0); marg=[]
        for mm,s in((hi,-1),(lo,1)): # barrier
            D=add(mul(a,mm),b)
            if rng(D,h)[1]>=0: return None
            E=add(mul(mul(St,der(mm)),D),sc(-4,mul(mm,add(mul(t,D),sc(-1,add(mul(A,mm),B))))))
            r=rng(sc(s*-sg,E),h)
            if r[0]<=0: return None
        mid=sc(Fr(1,2),add(hi,lo)); w=rng(sc(Fr(1,2),add(hi,sc(-1,lo))),h)
        if w[0]<=0: return None
        w=w[1]; D0=add(mul(a,mid),b); D02=mul(D0,D0); hf=float(h)
        ss=np.linspace(0,hf,12); me=sum(float(c)*ss**k for k,c in enumerate(mid)); fit=np.polynomial.polynomial.polyfit(ss/hf,Gm(float(t0)+ss,me),3)/hf**np.arange(4)
        lof=sum(float(c)*ss**k for k,c in enumerate(lo)); hif=sum(float(c)*ss**k for k,c in enumerate(hi)); tt=float(t0)+ss
        gm=Gm(tt,me); sp=max(abs(Gm(tt,lof)-gm).max(),abs(Gm(tt,hif)-gm).max())
        for eps in [z.tol*x/4+sp*y for x,y in((1,1),(2,1.05),(4,1.15),(4,1.3))]:
            c=[rat(x,2**16) for x in fit]; c[0]+=rat(-sg*eps,2**16)
            g=add(sc(4,t),sc(-1,mul(c,St)))
            R0=add(mul(g,D02),sc(-4,add(mul(mul(A,a),mul(mid,mid)),add(sc(2,mul(mul(A,b),mid)),mul(B,b)))))
            R1=add(sc(2,mul(g,mul(D0,a))),sc(-4,add(sc(2,mul(mul(A,a),mid)),sc(2,mul(A,b)))))
            R2=add(mul(g,mul(a,a)),sc(-4,mul(A,a)))
            m1=max(map(abs,rng(R1,h))); m2=max(map(abs,rng(R2,h)))
            if rng(sc(sg,R0),h)[0]>w*m1+w*w*m2: return lo,hi,c,sum(ck*h**(k+1)/(k+1) for k,ck in enumerate(c))
        return None
    def run(z,tol,hmin=Fr(1,8192)):
        z.tol=tol; out=[]; st=[(Fr(k,4)-1,Fr(1,4)) for k in range(7,-1,-1)]
        while st:
            t0,h=st.pop(); r=z.piece(t0,h)
            if r is None:
                h/=2
                if h<hmin: return None,float(t0)
                st+=[(t0+h,h),(t0,h)]
            else: out.append((t0,h)+r)
        return out,float(sum(o[5] for o in out))
def q(x): x=Fr(x); return str(x.numerator) if x.denominator==1 else f'{x.numerator}/{x.denominator}'
def L(p): return '['+', '.join(map(q,p))+']'
def ev(p,x): return sum(c*x**i for i,c in enumerate(p))
if __name__=='__main__':
    # arguments: r|f (time direction), name, y on the positive y-axis, relative widths below and above in 1/r^2,
    # tolerance, log2 of the denominators, output file
    name,y0,dl,du,tol,lq,out=sys.argv[2],*map(float,sys.argv[3:7]),int(sys.argv[7]),sys.argv[8]
    v=(y0/2)**2; z=T(v,(dl/v,du/v),2**lq); o,I=z.run(tol,Fr(1,2**16)); assert o,(I,z.J)
    N=8; ks='⟨'+', '.join(map(q,[KA,1]+c4))+'⟩'
    P=[(t0,h,lo,hi,[Fr(0)]+[c/(i+1) for i,c in enumerate(cc)]) for t0,h,lo,hi,cc,_ in o]
    f=open(out,'w'); f.write('module\n\npublic import Gasull3.Chain\n\n/-! Certificate data, generated by `scripts/make_cert.py`. -/\n\n@[expose] public section\n\nnamespace Gasull3\n\n')
    st=(Fr(-1),P[0][2][0],P[0][3][0],Fr(0)); first=st; names=[]; states=[]
    for j in range(0,len(P),N):
        C=P[j:j+N]; nm=f'{name}_{j//N}'; names.append(nm); t,l,hh,phi=st
        for t0,h,lo,hi,ph in C: assert t==t0; t,l,hh,phi=t+h,ev(lo,h),ev(hi,h),phi+ev(ph,h)
        en=(t,l,hh,phi); states.append(en)
        f.write(f'def {nm} : List Piece := [\n'+',\n'.join(f'  ⟨{q(h)}, {L(lo)},\n   {L(hi)},\n   {L(ph)}⟩' for t0,h,lo,hi,ph in C)+']\n\n')
        f.write(f'theorem {nm}_ok : chain {ks}\n    ({", ".join(map(q,en))})\n    '+' '.join(f'({q(x)})' for x in st)+f' {nm} = true := by\n  decide +kernel\n\n'); st=en
    lst=' ++ ('.join(names)+')'*(len(names)-1); pf=names[-1]+'_ok'
    for n in names[-2::-1]: pf=f'chain_append _ {n}_ok <|\n    {pf}'
    f.write(f'/-- The full tube. -/\ndef {name} : List Piece :=\n  {lst}\n\ntheorem {name}_ok : chain {ks}\n    ({", ".join(map(q,st))})\n    '+' '.join(f'({q(x)})' for x in first)+f' {name} = true :=\n  {pf}\n\nend Gasull3\n')
    print(name,'pieces',len(P),'start',*map(q,first),'end',*map(q,st))
