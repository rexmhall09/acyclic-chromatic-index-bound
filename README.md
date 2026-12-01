# Constant 55a (acyclic chromatic index): $C_{55} \le 3.048$

**Claim.** Every graph of maximum degree $\Delta$ satisfies
$$\chi'_a(G)\ \le\ \lceil 3.048(\Delta-1)\rceil+1 ,$$
so $C_{55}\le 3.048$. The previous record is $3.142$ from Kirousis–Livieratos–Singh (KLS),
[arXiv:2602.14859](https://arxiv.org/abs/2602.14859), Feb 2026.

**What is new.** Only the counting step at the end of KLS changes. Everything else in KLS
is used as stated: the algorithm, the witness forests, Lemmas 1–6, the first equality of Lemma 7,
and the unordered-tree reduction. KLS take an exact per-node probability bound and replace it by
a uniform worst-case bound before counting trees. This note keeps the exact bound inside the
generating function. The improvement is $\gamma: 1.142 \to 1.048$.

## 1. The step of KLS that is improved

Fix $\gamma>0$ and suppose $(2+\gamma)(\Delta-1)+1$ colours are available. Put
$$q:=1-e^{-1/\gamma},\qquad a:=\frac{1}{\gamma q}.$$

**KLS Lemma 7, first equality.** Let $F$ be an unordered, unmarked forest whose internal nodes
have outdegrees $d_1,\dots,d_s$, with $d_i = 2k_i-2$ even and $\ge 4$. Let $V_F$ be the event that
$F$ can be marked as a witness forest. Then
$$\Pr[V_F] = O\Big(\prod_{i=1}^{s}\tfrac1\gamma\,q^{\,2k_i-3}\Big)= O\Big(\prod_{i=1}^{s}\tfrac1\gamma\,q^{\,d_i-1}\Big).$$
This is proved in KLS from their Corollary 3 by counting admissible sequences, and it holds for
every $\gamma>0$. Their Corollary 2 only uses $1-x>e^{-x/(1-x)}$.

**What KLS do next.** They spread the factor $q^{d_i-1}$ over the $d_i$ children, bound each
node's share by $q^{3/4}$ (the worst case $d_i=4$), and drop $1/\gamma\le 1$. That gives
$O(q^{3n/4})$ for an $n$-node forest. They then multiply by the number of unordered trees,
which grows like $\rho^{-n}$ with $\rho\approx 0.6677$. The requirement $q^{3/4}<\rho$ gives
$\gamma\ge 1.142$.

**Exact bookkeeping.** For a tree, $n=|F|=1+\sum_i d_i$, so
$$\prod_i \tfrac1\gamma q^{d_i-1} = \gamma^{-s}q^{\,n-1-s} = a^{s}\,q^{\,n-1}.$$
For forests with a bounded number of trees the same bound holds up to constants.
So the quantity in the proof of KLS Lemma 3 satisfies
$$\sum_{|F|=n}\Pr[V_F]\;=\;O\Big(q^{\,n}\sum_{i} t(n,i)\,a^{i}\Big),$$
where $t(n,i)$ is the number of unordered rooted trees with $n$ nodes and $i$ internal nodes,
every internal node having even outdegree $\ge 4$. Forests with a bounded number $r$ of trees
are handled by $T^r$, which has the same radius of convergence. Let
$T(z,w)=\sum_{n,i}t(n,i)w^iz^n$.

**Lemma A.** Suppose $T(z_0,A)<\infty$ for some $A\ge a$ and some $z_0>q$. Then
$\sum_{|F|=n}\Pr[V_F]=O((q/z_0)^n)$, which is inverse exponential. So KLS Lemma 3 holds for
this $\gamma$, and their Main Theorem gives $\chi'_a(G)\le\lceil(2+\gamma)(\Delta-1)\rceil+1$.

*Proof.* We have $\sum_i t(n,i)a^i \le \sum_i t(n,i)A^i \le T(z_0,A)\,z_0^{-n}$. ∎

## 2. The generating function

Unordered trees satisfy $\mathcal T = \mathcal Z\times \mathrm{MSet}(\mathcal T)$. Restricting the
multiset size to $0$ or an even number $\ge 4$, and marking each internal node by $w$, gives the
following (Flajolet–Sedgewick, Pólya exponential). It is KLS eq. (5) with a weight added.
$$T(z,w)=z\Big(1+w\,\Psi\big(T(z,w),T(z^2,w^2),T(z^3,w^3),\dots\big)\Big),$$
$$\Psi(p_1,p_2,\dots)=\sum_{d\ \text{even}\ \ge 4} Z(S_d)(p_1,p_2,\dots)
=\tfrac12\Big[e^{\sum_j p_j/j}+e^{\sum_j(-1)^jp_j/j}\Big]-1-\tfrac{p_1^2+p_2}{2}.$$

Two features matter:

* **The $j$-th Pólya term carries $w^j$, not $w$.** An earlier draft of this computation used
  $T(z^j,w)$, which is wrong for $w\ne1$ and does not even give integer coefficients. A
  brute-force enumeration caught it (`crosscheck.py`).
* **$\Psi$ has nonnegative coefficients in the $p_j$**, because cycle indices do. So $\Psi$ is
  monotone in each argument.

**Structural fact.** Every tree counted satisfies $i\le (n-1)/4$, since each internal node has
at least 4 children. With $A\ge1$ this gives, for $j\ge2$:

* $A^{ji}z^{jn}\le A^{i}z^{n}\,r^{(j-1)n}$, where $r:=A^{1/4}z<1$.
* $A^{ji}z^{jn}\le A^{2i}z^{2n}\,r^{\,j-2}$.

`bivar.py` computes $t(n,i)$ exactly in integers from the recurrence. `crosscheck.py` checks
these counts against a direct enumeration of the trees for $n\le 25$, with exact agreement.

## 3. Lemma C: a finite value of $T(z_0,A)$ from a supersolution

**Lemma C.** Fix $N$ and $J$, rationals $A\ge1$ and $z_0$ with $r=A^{1/4}z_0<1$, and $y_0>0$.
Define
$$X_j=\sum_{n\le N}\sum_i t(n,i)A^{ji}z_0^{jn}+r^{(j-1)(N+1)}y_0\quad(2\le j\le J),$$
$$X_j=X_2\,r^{\,j-2}\quad(j>J).$$
If $z_0\big(1+A\,\Psi(y_0,X_2,X_3,\dots)\big)\le y_0$, then $T(z_0,A)\le y_0$.

*Proof.* Let $\Phi(f)=z(1+w\Psi(f(z,w),f(z^2,w^2),\dots))$ and iterate $f_0=0$,
$f_{k+1}=\Phi(f_k)$. Because $\Phi$ is monotone in coefficients, $0\le f_k\le f_{k+1}\le T$
coefficientwise. Moreover $f_k\to T$ coefficientwise, since coefficient $n$ is exact after
$n$ steps. Every $f_k$ only contains monomials with $i\le(n-1)/4$.

Assume $f_k(z_0,A)\le y_0$. The coefficients of $f_k$ are at most $t(n,i)$. Split
$f_k(z_0^j,A^j)$ at $n=N$ and use the structural fact on the part $n>N$. This gives
$f_k(z_0^j,A^j)\le X_j$ for $2\le j\le J$. For $j>J$, the second inequality of the structural
fact gives $f_k(z_0^j,A^j)\le r^{j-2}f_k(z_0^2,A^2)\le X_j$. Since $\Psi$ is monotone,
$f_{k+1}(z_0,A)\le z_0(1+A\Psi(y_0,X_2,\dots))\le y_0$.

By induction every $f_k(z_0,A)\le y_0$. Monotone convergence then gives $T(z_0,A)\le y_0$. ∎

The infinite tails are summed in closed form:
$$\sum_{j>J}\frac{X_j}{j}=\frac{X_2}{r^2}\Big(-\log(1-r)-\sum_{j\le J}\frac{r^j}{j}\Big),$$
and the same with $(-1)^j$ and $\log(1+r)$.

## 4. The certificate (`certify.py`)

All arithmetic is python-flint `arb` ball arithmetic at 256 bits, and the counts are exact
integers. Output for $\gamma_0=1.048$ (`cert_1048.txt`):

```
gamma0             = 131/125 = 1.048
q = 1 - e^{-1/g}   = [0.61487929458855516338 +/- 2.73e-21]
a = 1/(g q)        = [1.5518468123421558800 +/- 3.87e-20]    A = 775923406171079/500000000000000 (certified A > a)
z0                 = 153719977366963/250000000000000 (certified z0 > q)
y0                 = 6197/5000
N, J               = 60 60
margin y0 - z0(1+A Psi) = [0.00051730523284406991608 +/- 3.27e-26]
CERTIFIED (margin > 0): True
```

Lemma C gives $T(z_0,A)\le y_0$ with $z_0>q$ and $A>a$. Lemma A then gives the claim with
$\gamma=1.048$, so $C_{55}\le 3.048$. Running time is about 4 seconds.

### Sanity checks

* **KLS's $\rho$ is reproduced.** With $A=1$ (KLS's unweighted count), the same code certifies
  $T(0.6677,1)<\infty$ and fails at $z_0=0.66771$. KLS state $0.6677\le\rho\le0.6678$.
  Solving the characteristic system gives $\rho=0.667705$.
* **The certificate fails where it should.** Numerically the exact threshold is
  $\gamma^*\approx1.04777$ (`charsys2.py`), and the certificate fails at $\gamma_0=1.047$. So
  $3.048$ is essentially the limit of this method. Going further would need a better
  per-cycle bound (KLS Lemma 5) or a different witness structure.
* **The counts are right.** `crosscheck.py` compares them with an explicit enumeration of
  the unordered trees for $n\le25$.

## 5. Caveats

* The result depends on KLS (arXiv v1, unrefereed as far as we know). In particular it depends
  on their reduction to unordered witness forests and on the first equality of their Lemma 7.
  The improvement here is independent of the KLS-specific ideas: given that equality, the
  counting in §§1–3 is elementary.
* The Main Theorem's form $\lceil(2+\gamma)(\Delta-1)\rceil+1$ is inherited from KLS.

## Files

* `certify.py`: the rigorous certificate (python-flint).
* `bivar.py`: exact bivariate tree counts.
* `crosscheck.py`: brute-force enumeration check of the counts.
* `charsys2.py`: floating-point threshold search ($\gamma^*\approx1.04777$; reproduces KLS's $\rho$).
* `cert_1048.txt`: certificate output.

Requirements: `pip install python-flint sympy`; run `python certify.py`.

Prepared with AI assistance (Claude, Anthropic).
