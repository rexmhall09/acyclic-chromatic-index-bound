"""Independent check of the coefficients of T(z,a) = sum_F a^{in(F)} z^{|F|} (unordered rooted trees,
internal outdegrees even >= 4) by direct multiset enumeration (no cycle-index / exp formula),
compared with bivar.counts (Polya/cycle-index recurrence) used by certify.py."""
import sympy as sp
from functools import lru_cache
from itertools import combinations_with_replacement
a=sp.symbols('a')
NMAX=25
# trees[n] = list of canonical forms (sorted tuples) with n nodes, each tagged by #internal
@lru_cache(None)
def trees(n):
    if n==1: return (((),0),)
    out=set()
    # children multiset: sizes sum to n-1, count d even >=4
    def parts(rem, maxsize, d):
        if rem==0:
            if d>=4 and d%2==0: yield ()
            return
        for s in range(min(rem,maxsize),0,-1):
            for rest in parts(rem-s, s, d+1):
                yield (s,)+rest
    for p in parts(n-1, n-1, 0):
        # choose trees for each size as multiset
        from collections import Counter
        c=Counter(p); opts=[[]]
        for s,k in c.items():
            new=[]
            for combo in combinations_with_replacement(range(len(trees(s))), k):
                for o in opts: new.append(o+[trees(s)[i] for i in combo])
            opts=new
        for o in opts:
            key=tuple(sorted(o, key=repr))
            out.add((key, 1+sum(x[1] for x in key)))
    return tuple(sorted(out, key=repr))
brute=[sp.Integer(0)]*(NMAX+1)
for n in range(1,NMAX+1):
    brute[n]=sp.expand(sum(a**t[1] for t in trees(n)))
# exact bivariate counts used by certify.py
from bivar import counts
C=counts(NMAX)
ok=all(sp.expand(brute[n]-sum(c*a**i for i,c in enumerate(C[n])))==0 for n in range(1,NMAX+1))
for n in range(1,NMAX+1,2): print(n, brute[n])
print("bivar.counts == brute-force enumeration for n <=",NMAX,":",ok)
