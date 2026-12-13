# Sectorial normalization of a prepared saddle-node

[Dulac.Node.exists_fiber](../Dulac/Node/Normalization.lean) takes a positive
integer $k$, a real polynomial $P$ with $P(0)\ne0$, and a real
analytic germ $B(x,y)$. For the prepared field

$$
X=x^{k+1}\partial_x+
   (P(x)y+x^{k+1}B(x,y))\partial_y
$$

it constructs a [Fiber](../Dulac/SaddleNode/Fiber.lean) on a rectangle
$0<x<r,\ |y|<s$. Its complex coordinate $V$ is jointly real analytic,
satisfies $XV=P(x)V$, and has $|V-y|<s/8$ and
$\Re(\partial_y V)>0$. For $0<c<s$, the full complex germ $V(x,c)$
belongs to the one-variable chamber class and tends to $c$.

This supplies the normalization needed for Proposition 2.32. The manuscript
uses the Martinet–Ramis normal form and summability theorem (Theorem 2.31),
then transfers the lateral sum to winding domains. The Lean proof constructs
weighted holomorphic sums directly. It makes no claim about Borel summability
or the full classification of saddle-nodes.

## A scalar equation

In the coordinate $w=x^{-k}$, use the union of the half-planes
$\Re w-a\Im w>L$ and $\Re w-\Im w>L$, with $0<a<1$, $L\ge2$.
Each term $g_i$ of a [family](../Dulac/Summability/Family.lean) is also
holomorphic on the disc $L(i+1)|x|^k<1$. A bound $M_i$ on both
domains contributes $r^i M_i$ to the total cost, where $r>1$.

To solve $x^{k+1}u'+\lambda u=g$ for real $\lambda\ne0$, take
$e=\operatorname{sgn}(\lambda)a/2-\mathrm i$. Translation by $te$
preserves both half-planes for $t\ge0$. The contribution of $g_i$
on the interval $[j,j+1]$ is

$$
 \frac e k\int_j^{j+1}\exp(-\lambda et/k)\,
    g_i\!\left(x(1+te x^k)^{-1/k}\right)\,dt .
$$

It extends across zero on the disc of index $i+j+1$.
[Applying the differential operator](../Dulac/Summability/Segment.lean)
gives an endpoint difference that telescopes in $j$. For
$|\lambda|\ge b>0$ and $1<r<\exp(ba/(2k))$,
[Family.exists_solve](../Dulac/Summability/Resolvent.lean) bounds the
solution cost by $C(a,k,b,r)/|\lambda|$ times the input cost.

## The fiber coordinate

Scale $y=S z$ and write $B(x,S z)/S=\sum b_j(x)z^j$ and
$V(x,S z)/S=\sum q_n(x)z^n$. The
[coefficient equations](../Dulac/Node/Channels.lean) are

$$
x^{k+1}q_n'+P(0)(n-1)q_n
=-(n-1)(P(x)-P(0))q_n
  -x^{k+1}\sum_{j=0}^n b_j(x)(n-j+1)q_{n-j+1}.
$$

For $n\ne1$, the scalar estimate absorbs the factor $n+1$ because
$n+1\le3|n-1|$. For $n=1$, cancel $x^{k+1}$ and use a
[radial primitive](../Dulac/Saddle/RadialPrimitive.lean) with initial
value $q_1(0)=1$. Shrinking the domain makes the cost of each
[successive correction](../Dulac/Node/Iteration.lean) at most half the
preceding uniform bound. Thus [every coefficient](../Dulac/Node/Coefficients.lean)
has cost at most two. The resulting series is
[jointly analytic](../Dulac/Node/FibreSeries.lean) and
[satisfies the equation](../Dulac/Node/Equation.lean).

## Agreement across directions

For each $0<d<\pi/(8k)$, choose $a$ with $2\arctan a<kd$.
[Directional transfer](../Dulac/Saddle/DirectionalTransfer.lean) then
gives a chamber representative with integer exponents and weight $k$.
Changing $a$ also changes the integration rays. On a smaller domain
common to both constructions, [bounded-solution estimates](../Dulac/Node/Compare.lean)
force all coefficient differences to vanish. This proves that every
direction represents [the same germ on the positive ray](../Dulac/Node/Chamber.lean).
