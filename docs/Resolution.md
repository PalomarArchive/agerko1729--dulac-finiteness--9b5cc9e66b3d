# Resolving the compactified field

The proof of §7 needs a compact surface with local analytic models at
infinity, including above singular directions. The Lean proof constructs
such a surface. It proves termination for the polynomial models that occur
here. It does not invoke a general theorem on resolution of foliations.
Declaration names in this guide omit the prefix $\texttt{Dulac}$.

## Polynomial models

The [homogeneous form](../Dulac/Geometry/Form.lean) represents the planar
equation in three coordinates. It satisfies the Euler relation. Choosing
the least simultaneous degree makes the leading restriction at
infinity nontrivial, including in the case of a radial top part. For
relatively prime components, [projective finiteness](../Dulac/Geometry/Projective.lean)
gives finitely many complex singular directions. On the unit sphere the
resulting real field is tangent to the sphere. The six signed coordinate
charts model it by polynomial pairs times nonvanishing analytic multipliers.
This covers the equator. The original plane is identified with the open
upper hemisphere.

## Why the blow-ups stop

The main local result is [Resolution.resolved](../Dulac/Resolution/Termination.lean).
Its input is a polynomial pair $p,q$ with finitely many common complex
zeros. Its output is an inductive tree. A leaf is regular or has a
triangular linearization with at least one nonzero diagonal entry. Coordinate
exchanges are allowed. The two charts at an internal vertex have the same
time exponent and together cover all real exceptional directions.

1. [Elimination](../Dulac/Resolution/Elimination.lean) constructs an
   identity $a p+b q=x^n M$ with $M(0)\ne 0$. Use a polynomial vanishing on
   the nonzero first coordinates of the finite zero set and apply the
   Nullstellensatz. In the chart $(x,y)=(u,u(v+c))$, a removable power of
   $u$ in the transformed field lowers this bound.
2. An outer induction keeps track of the multiplicity along the marked
   axis $x=0$. In the transverse case, $p(0,y)$ has a nonzero coefficient
   of order at most $m$. In the invariant case, $p=x f$ and either
   $f(0,y)$ has one through order $m$ or $q(0,y)$ has one through
   order $m+1$. At each $m$, induct on $n$, proving the invariant case
   before the transverse case. The [exceptional profiles](../Dulac/Resolution/Profiles.lean)
   and the [multiplicity bounds](../Dulac/Resolution/Multiplicity.lean)
   govern the two charts. A drop in $m$ allows a new elimination bound.
3. The order-one nilpotent case can retain both numerical bounds in the
   vertical chart. [Nilpotent.lean](../Dulac/Resolution/Nilpotent.lean)
   identifies the corner with two invariant axes. [Tree.lean](../Dulac/Resolution/Tree.lean)
   resolves it using the leading angular polynomial and the two marked
   directions. In particular, a nonzero angular polynomial of degree at
   most two with a root at zero has only simple roots away from zero.

[Resolved.finite_depth](../Dulac/Resolution/Finite.lean) turns the
inductive tree into a natural-number depth bound by finiteness of the
singular exceptional directions.

## From local charts to one compact surface

The [oriented blow-up](../Dulac/Surface/Direction.lean) replaces a punctured
region by the graph of the direction from the centre, in a larger ambient
product space. Taking the closure retains the physical directions over the
centre. Local analytic divided differences and the inverse function theorem
give directional coordinates. [Glue.lean](../Dulac/Surface/Glue.lean)
provides a smooth ambient field that agrees with the local models on the
surface. The orbit and crossing arguments are transported through each step.

[Surface.Phase.resolve](../Dulac/Surface/Global.lean) first bounds the
depth uniformly. At each depth it inducts on the number of remaining
centres of maximal depth. All new singularities over a removed centre have
smaller depth. [Geometry.Form.global_resolution](../Dulac/Surface/Spherical.lean)
applies this result to the compactified field. See the
[dynamical reduction](Dynamics.md) for the use of the resulting surface.
