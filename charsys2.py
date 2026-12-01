import numpy as np
from math import exp, log
from scipy.optimize import brentq
from bivar import counts
N=70
C=counts(N)
def T(z,w): return sum(c*w**i*z**n for n,row in enumerate(C) for i,c in enumerate(row) if c)
def solvable(z,a,J=60):
    X=[None,None]+[T(z**j,a**j) for j in range(2,J+1)]
    S1r=sum(X[j]/j for j in range(2,J+1)); S2r=sum((-1)**j*X[j]/j for j in range(2,J+1))
    ys=np.linspace(0,3,30001)
    psi=0.5*(np.exp(ys+S1r)+np.exp(-ys+S2r))-1-0.5*(ys*ys+X[2])
    return (z*(1+a*psi)-ys).min()
def R_of(g):
    q=1-exp(-1/g); a=1/(g*q)
    return q, brentq(lambda z: solvable(z,a),0.45,0.66,xtol=1e-12)
if __name__=="__main__":
    print("a=1:", brentq(lambda z: solvable(z,1.0),0.5,0.75,xtol=1e-12))
    for g in [1.04,1.06,1.08,1.1]:
        q,R=R_of(g); print(g,q,R,R/q)
    gs=brentq(lambda g:(lambda qR:qR[1]-qR[0])(R_of(g)),1.0,1.142,xtol=1e-7); print("gamma*",gs)
