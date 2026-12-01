"""Exact integer counts t[n][i] = #unordered rooted trees with n nodes, i internal nodes,
every internal node of even outdegree >= 4.  Recurrence from
   T(z,w) = z [1 + w Psi(T(z,w), T(z^2,w^2), ...)],
   Psi = 1/2[exp(sum_j p_j/j) + exp(sum_j (-1)^j p_j/j)] - 1 - (p_1^2 + p_2)/2,
computed with exact Fractions on bivariate polynomials (then checked integral)."""
from fractions import Fraction
def counts(N):
    I = (N-1)//4 + 1
    Z = lambda: [Fraction(0)]*(I+1)
    t = [Z() for _ in range(N+1)]; t[1][0] = Fraction(1)
    P = [Z() for _ in range(N+1)]; Q = [Z() for _ in range(N+1)]
    E1 = [Z() for _ in range(N+1)]; E2 = [Z() for _ in range(N+1)]
    E1[0][0] = E2[0][0] = Fraction(1)
    def mul(A, B):
        C = Z()
        for i, x in enumerate(A):
            if x:
                for k, y in enumerate(B):
                    if y and i+k <= I: C[i+k] += x*y
        return C
    for n in range(2, N+1):
        m = n-1
        # P[m] = sum_{d | m} T_{m/d}(w^d)/d
        Pm = Z(); Qm = Z()
        for d in range(1, m+1):
            if m % d: continue
            for i, x in enumerate(t[m//d]):
                if x and i*d <= I:
                    Pm[i*d] += x/d
                    Qm[i*d] += (x/d if d % 2 == 0 else -x/d)
        P[m] = Pm; Q[m] = Qm
        e1 = Z(); e2 = Z()
        for k in range(1, m+1):
            a1 = mul(P[k], E1[m-k]); a2 = mul(Q[k], E2[m-k])
            for i in range(I+1): e1[i] += k*a1[i]; e2[i] += k*a2[i]
        E1[m] = [x/m for x in e1]; E2[m] = [x/m for x in e2]
        sq = Z()
        for k in range(1, m):
            s = mul(t[k], t[m-k])
            for i in range(I+1): sq[i] += s[i]
        T2 = Z()
        if m % 2 == 0:
            for i, x in enumerate(t[m//2]):
                if x and 2*i <= I: T2[2*i] += x
        psi = [(E1[m][i]+E2[m][i])/2 - (sq[i]+T2[i])/2 for i in range(I+1)]
        new = Z()
        for i in range(I):
            new[i+1] = psi[i]
        t[n] = new
    out = []
    for n in range(N+1):
        row = []
        for i, x in enumerate(t[n]):
            assert x.denominator == 1 and x >= 0, (n, i, x)
            row.append(int(x))
        out.append(row)
    return out
if __name__ == "__main__":
    import sys
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    c = counts(N)
    for n in range(1, min(N,21)+1, 2): print(n, c[n])
