#!/usr/bin/env python3
"""
Rigorous certificate for   C_55 <= 2 + gamma0   (default gamma0 = 1.048, i.e. C_55 <= 3.048).

Setting (see README.md for the full argument).  Kirousis-Livieratos-Singh (arXiv:2602.14859,
"KLS") show, in the first equality of their Lemma 7, that an unordered unmarked witness forest F
whose internal nodes have outdegrees d_1,...,d_s (all even, >= 4) occurs with probability
        Pr[V_F] = O( prod_i (1/gamma) q^{d_i - 1} ),       q := 1 - exp(-1/gamma),
when (2+gamma)(Delta-1)+1 colours are available.  Writing n = |F| = 1 + sum d_i (one tree) this is
        O( a^{s} q^{n-1} ),     a := 1/(gamma q).
KLS then weaken this to q^{3n/4} and count trees with weight 1.  We keep the exact weight:
the sum over n-node trees is  q^{n-1} * sum_i t(n,i) a^i,  where t(n,i) = number of unordered
rooted trees with n nodes and i internal nodes, every internal node of even outdegree >= 4.
It is inverse exponential in n as soon as the bivariate series T(z,a) = sum t(n,i) a^i z^n
converges at some z0 > q.  This script proves T(z0, A) <= y0 < infinity for explicit rationals
A >= a and z0 > q (supersolution argument, README "Lemma C").

Ingredients (all arithmetic in python-flint arb ball arithmetic, 256 bits; counts are exact ints):
  T = z (1 + w Psi(T(z,w), T(z^2,w^2), T(z^3,w^3), ...)),
  Psi(p_1,p_2,...) = sum_{d even >= 4} Z(S_d)(p_1,p_2,...)          (nonnegative coefficients)
                   = 1/2[exp(sum_j p_j/j) + exp(sum_j (-1)^j p_j/j)] - 1 - (p_1^2 + p_2)/2.
  Certificate inequality:   z0 (1 + A Psi(y0, X_2, X_3, ...)) < y0   with
     X_j = sum_{n<=N} sum_i t(n,i) A^{j i} z0^{j n} + r^{(j-1)(N+1)} y0     (2 <= j <= J)
     X_j = X_2 r^{j-2}                                                 (j > J, summed in closed form)
  where r = A^{1/4} z0 < 1 (uses i <= (n-1)/4 and A >= 1).
"""
import sys
from fractions import Fraction
from flint import arb, ctx
from bivar import counts

ctx.prec = 256


def F2arb(fr):
    return arb(fr.numerator) / arb(fr.denominator)


def rat_above(x, digits=15):
    """A rational number certified >= the arb ball x."""
    v = Fraction(round(float(x.mid()) * 10**digits) + 2, 10**digits)
    assert F2arb(v) > x, "rat_above failed"
    return v


def margin(C, N, J, A, z0, y0):
    """Ball containing y0 - z0(1 + A Psi(y0, X_2, ...)); certificate needs it > 0."""
    A_, z, y = F2arb(A), F2arb(z0), F2arb(y0)
    r = A_.root(4) * z
    assert r < 1
    X = {}
    for j in range(2, J + 1):
        zj, Aj = z ** j, A_ ** j
        s = arb(0)
        for n in range(1, N + 1):
            zn = zj ** n
            for i, c in enumerate(C[n]):
                if c:
                    s += c * Aj ** i * zn
        X[j] = s + r ** ((j - 1) * (N + 1)) * y
    S1 = y + sum((X[j] / j for j in range(2, J + 1)), arb(0))
    S2 = -y + sum(((-1) ** j * X[j] / j for j in range(2, J + 1)), arb(0))
    c2 = X[2] / r ** 2
    S1 += c2 * (-(1 - r).log() - sum((r ** j / j for j in range(1, J + 1)), arb(0)))
    S2 += c2 * (-(1 + r).log() - sum(((-r) ** j / j for j in range(1, J + 1)), arb(0)))
    psi = (S1.exp() + S2.exp()) / 2 - 1 - (y * y + X[2]) / 2
    return y - z * (1 + A_ * psi)


def certify(gamma0, N=60, J=60, z_rel=Fraction(1, 10**6)):
    g = F2arb(gamma0)
    q = 1 - (-1 / g).exp()
    a = 1 / (g * q)
    A = rat_above(a)                       # rational A >= a  (A >= 1 as well)
    z0 = rat_above(q * (1 + F2arb(z_rel)))  # rational z0 > q
    assert F2arb(z0) > q and F2arb(A) > a and A >= 1
    C = counts(N)
    # pick y0 on a grid maximising the margin (any y0 with positive margin is a certificate)
    best = None
    for k in range(1, 301):
        y0 = Fraction(k, 200)
        m = margin(C, N, J, A, z0, y0)
        if best is None or m.mid() > best[1].mid():
            best = (y0, m)
    y0, m = best
    # refine
    for k in range(-50, 51):
        yy = y0 + Fraction(k, 20000)
        if yy <= 0:
            continue
        mm = margin(C, N, J, A, z0, yy)
        if mm.mid() > m.mid():
            y0b, m = yy, mm
    y0 = locals().get('y0b', y0)
    return dict(gamma0=gamma0, q=q, a=a, A=A, z0=z0, y0=y0, margin=m, ok=bool(m > 0), N=N, J=J)


if __name__ == "__main__":
    gamma0 = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(1048, 1000)
    r = certify(gamma0)
    print("gamma0             =", r['gamma0'], "=", float(r['gamma0']))
    print("q = 1 - e^{-1/g}   =", r['q'].str(20))
    print("a = 1/(g q)        =", r['a'].str(20), "   A =", r['A'], "(certified A > a)")
    print("z0                 =", r['z0'], "(certified z0 > q),  z0/q - 1 =", float(r['z0']) / float(r['q'].mid()) - 1)
    print("y0                 =", r['y0'])
    print("N, J               =", r['N'], r['J'])
    print("margin y0 - z0(1+A Psi) =", r['margin'].str(20))
    print("CERTIFIED (margin > 0):", r['ok'])
    if r['ok']:
        print("=> T(z0, A) <= y0, so witness-forest sums decay like (q/z0)^n and C_55 <= 2 + gamma0 =",
              2 + r['gamma0'], "=", float(2 + r['gamma0']))
    sys.exit(0 if r['ok'] else 1)
