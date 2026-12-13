# Recovery on winding domains

The Lean proof of the recovery assertion in Theorem 3.13 uses two
applications of the maximum-modulus principle. It follows the manuscript's
definitions of the domains, approximation, and coefficients. The analytic
argument is different. In particular, the Borel contour and inverse
Laplace transform lemmas of §§3.4–3.7 are unnecessary for this proof and
are not claimed here.

The main result is [Presentation.eqOn_iff](../Dulac/Recovery/Quasianalytic.lean),
in the namespace `Dulac.Recovery`. Two weighted presentations agree on the common
domain exactly when every collected coefficient agrees. The coefficient
space is an arbitrary complex Banach space. A presentation includes
summable weighted upper bounds on the individual supremum norms.
All estimates hold for every such majorant. The exponent set need only
be nonnegative and finite below each cutoff. [Grid.generated](../Dulac/Recovery/Grid.lean)
includes the finitely generated grids of (3.3).

[Presentation.coeff_product](../Dulac/Recovery/WeightedProduct.lean)
proves multiplicativity on additive grids. The product groups summands
by the sum of the indices. The majorant cost then multiplies exactly.
[Presentation.coeff_transport](../Dulac/Recovery/Restriction.lean)
handles (3.42) and bounded linear maps on coefficients. These results
are formulated on presentations. They do not construct the abstract
Banach quotient of presentations by the kernel of summation.

## The core estimate

Write $T=-\operatorname{Log}s$, $H(T)=T-\kappa\log T$,
$h=\Re H$, and $g_L(T)=h(T)-h(L)$.
The domain $D(L,\kappa)$ has $\Re T>L$ and $g_L>0$.
If $P$ is a pure-power polynomial with exponents at least $b>0$,
apply maximum modulus to

$$
   e^{b(H(T)-h(L))}P(T).
$$

This product tends to zero as $|T|\to\infty$ on the core since each
term has a factor of modulus at most a constant times
$|T|^{-b\kappa}$. On the finite boundary its norm is bounded by
$\|P\|_D$. Truncating by a large disc gives

$$
  \|P(T)\|\le \|P\|_D e^{-b g_L(T)}.
$$

The general form is [Core.maximum](../Dulac/Recovery/Maximum.lean).
For the first coefficient of exponent $a$, remove that term and apply
this estimate with $b>a$ below or equal to the next exponent.
On the real axis $g_L(L+t)\ge t-k\log(1+t)-1$ when $\kappa\le k$.
Choose $t$ so that $e^{-b g_L(L+t)}\le e^{-at}/2$.
The triangle inequality then bounds $e^{-aL}\|c_a(P)\|$ by a fixed
multiple of $\|P\|_D$. Peel off the smallest exponent repeatedly.
The constant for any finite cutoff depends only on its initial exponents,
the cutoff, and $k$. See [low_bound](../Dulac/Recovery/Estimate.lean).

Extend by continuity to the uniform closure. The same estimate applies
to the remainder after subtracting a finite initial polynomial.
If every coefficient vanishes, let $b\to\infty$ at any fixed point
of the core. For division by $s^\lambda$, restrict to a core with
$L'\ge L$ and $\kappa'(b-\lambda)\ge\kappa b$, where $b>\lambda$.
On this smaller core the exponential gain absorbs the division.
These statements are [Ser.coeff_ext](../Dulac/Recovery/Injectivity.lean),
[Ser.norm_divideTail](../Dulac/Recovery/Division.lean), and
[Ser.exists_divide](../Dulac/Recovery/ExactDivision.lean).
[Grid.generated_shift](../Dulac/Recovery/GridShift.lean) supplies a
finitely generated target grid. [Ser.holomorphic](../Dulac/Recovery/Holomorphic.lean),
[Ser.tendsto_coeff_zero](../Dulac/Recovery/Trace.lean),
[Ser.coeff_product](../Dulac/Recovery/Product.lean), and
[Ser.coeff_transport](../Dulac/Recovery/Naturality.lean) give the
other core properties.

## Independence of the weighted presentation

The estimate on a coefficient of summand $i$ costs at most a constant
times $e^{a L_i}$, which grows polynomially in $i$. It is absorbed
by the exponential weight. On the positive real axis use the core
estimate when $x>L_i$ and bound the summand and its initial polynomial
separately when $x\le L_i$. The resulting remainder after removing
powers below $b$ is $O(e^{-ax})$ for every $0\le a<b$.
This yields the coefficients recursively by actual radial limits.
See [Presentation.radial_coeff](../Dulac/Recovery/Asymptotics.lean) and
the comparison there of presentations with different parameters.

## Vanishing of a flat weighted sum

Here ordinary asymptotics alone do not suffice. Normalize the weighted
majorant to have sum at most one. Put

$$
 N(s,x)=\lceil e^{sx}\rceil,\qquad P_s(x,T)=\sum_{i<N(s,x)} f_i(T).
$$

In this notation $s$ is a real truncation rate. On any set where the
terms concerned are defined, increasing the truncation index from
$N(s,x)$ changes the sum by at most $r^{-N(s,x)}$, where $r>1$
is the weight. For each $0<q<s$ this is eventually smaller than
$d_q(x)=\exp(-\exp(qx))$. The low coefficients of the initial sum
obey a similar bound, since they are the negatives of the omitted
coefficient sums. See [Prefix](../Dulac/Recovery/Prefix.lean).

### Interpolation across successive bands

The coordinate used to measure a level is the real part of a
holomorphic function. Suppose a different holomorphic function $u_n$
is defined around each closed band of levels $X+n\pm1$. At lateral
boundaries and sufficiently far out within each band, its norm is
at most one. Assume the same bound on the first and all sufficiently
late central levels. If successive functions differ by at most
$2^{-n}/8$ between their two central levels, then their norms at the
central levels are at most two everywhere.

Indeed, let $M_n$ be the supremum of the central norms, raised to
one if smaller. On any band, the arithmetic mean of the bounds on
the two end faces bounds the norm on the central level. The proof
tilts by a holomorphic exponential and applies maximum modulus on a
bounded truncation. Consequently

$$
  M_{n+1}\le (M_n+M_{n+2})/2+2^{-n}/8.
$$

The sequence $M_n+2^{-n}$ is convex, so it cannot exceed two.
The precise hypotheses and proofs are in [Slab](../Dulac/Recovery/Slab.lean).

Apply this to $u_n(T)=\exp(K(F(T)-M(X)))P_s(X+n,T)$, with
$M(X)$ an upper bound for $\Re F$ at level $X$. Flatness in the
scale $\Re F$ controls all sufficiently late levels for each fixed
$K>0$. If $\Re F\le e^{b(x+1)}$ throughout the band of level $x$,
choosing $K=e^{aX}$ with $a\ge0,\ a+b<q<s$ leaves the successive
errors below $2^{-n}/8$ for all $n$ when $X$ is large.
At level $x=X+m$, wherever $\Re F-M(X)\ge e^{cX}$, the result
is decay by $d_t(x)$ for each $0<t<a+c$.
See [Slab.upgrade](../Dulac/Recovery/Upgrade.lean).

### First stage and descent

1. Start with the winding level $h=\Re H$, $F=H$, $M(X)=X$,
   and $s\omega_{\max}<1$. Every summand with $i<N(s,x)$ has
   core gain at least a positive multiple of $x$ on the band of
   level $x$, for all large $x$. To prove flatness there, choose
   any fixed large cutoff. The initial sum's low coefficients are
   superexponentially small. The remaining high terms decay by the
   core estimate. The band is unbounded, but as $|T|\to\infty$
   within it, $\Re T\to\infty$, so each finite sum tends to its
   small constant coefficient. Thus interpolation applies with
   arbitrarily small $b>0$, $m=1$, and $c=0$. This yields
   decay by every $d_t$ with $0<t<s$.
   See [LogSlab](../Dulac/Recovery/LogSlab.lean).
2. On a strip $|\Im T|\le W$ the ratio $h(T)/\Re T$ tends to
   one. The change of truncation index is absorbed by the weighted
   error bound. Hence the result holds with level $\Re T$.
   See [Angles](../Dulac/Recovery/Angles.lean).
3. For an arbitrary $s>0$, use induction on the number of orders
   with $\omega s\ge1$. Suppose $W<\theta\omega$ for every such
   order and let $\omega_0$ be the smallest one. Choose a wider
   strip of half-width $Y$ with
   $\max(W,\pi\omega_0/2)<Y<\theta\omega_0$.
   This is possible because $\theta>\pi/2$.
   Its frequency $b=\pi/(2Y)$ is less than $1/\omega_0$.
   Choose $b<s'<1/\omega_0$. Fewer orders obstruct $s'$, so
   induction gives decay at some rate above $b$ on the wider strip.
   The change from $P_{s'}$ to $P_s$ has the same smallness.
   This proves flatness in the scale $\Re F$ for $F(T)=e^{bT}$.
   Now $\Re F=0$ on the sides of the wider strip and
   $\Re F\ge e^{b\Re T}\cos(bW)$ on the narrower strip. With
   $M(X)=e^{bX}$ a sufficiently large fixed $m$ gives the gain
   with $c=b$. Interpolation yields every decay rate below $s$.
   See [Strip](../Dulac/Recovery/Strip.lean) and
   [Descent](../Dulac/Recovery/Descent.lean).
4. A positive strip narrower than all $\theta\omega$ for
   $\omega>0$ is eventually contained in the common domain.
   There every rate $s$ is admissible. Replace the partial sums
   by the actual holomorphic sum. The interpolation errors vanish
   exactly, allowing arbitrarily large $K$ at fixed $X$.
   The sum is zero on an open substrip and hence on the connected
   common domain. See [Quasianalytic](../Dulac/Recovery/Quasianalytic.lean).
