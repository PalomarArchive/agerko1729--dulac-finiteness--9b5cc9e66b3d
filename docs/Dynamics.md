# From polynomial trajectories to a return word

This guide follows the reduction of Theorem 1.1 in §§7–8 of the unpublished manuscript. Declaration names below omit the common `Dulac.` prefix.

## What is counted

[Trajectory.lean](../Dulac/Trajectory.lean) defines `Plane` as `ℝ × ℝ` and `Poly` as `MvPolynomial (Fin 2) ℝ`. The two components of `field P Q` evaluate the polynomials at the same ordered pair of coordinates. The proposition `DulacFiniteness` is

```lean
∀ P Q : Poly, (limitCycles (field P Q)).Finite
```

An `IsPeriodicOrbit X s` witness is a solution $\gamma$ on the entire real line with $\gamma'(t)=X(\gamma(t))$, a positive period, two unequal values and image $s$. For `IsLimitCycle X s`, some open neighbourhood of $s$ must contain no other **whole** nonconstant periodic orbit. This permits nearby trajectories to pass through the neighbourhood. Changing the starting point or traversing an orbit repeatedly leaves the counted set unchanged. The result gives finiteness for each fixed pair of polynomials, with arbitrary degrees and real coefficients.

## How an infinite family gives a graph

1. **Common factors and infinity.** A nonconstant periodic solution avoids zeros of its field by uniqueness. Changing time along each orbit gives `limitCycles_mul_subset`, so it suffices to treat relatively prime components. Elimination gives `finite_affine_zeros` over the complex plane. `Geometry.dulacFiniteness_of_upper` reduces the count to cycles on the open upper hemisphere. Its closure includes points at infinity. On each physical surface, `limitCyclesIn` tests isolation among cycles confined to that surface.
2. **Crossings and resolution.** `IsPeriodicOrbit.homeomorphic_circle` uses the least positive period. Jordan separation and a continuous choice of normal direction give `IsPeriodicOrbit.one_crossing` for a transverse arc. The crossing property passes to the physical surface through the changes of coordinates. `Geometry.Form.global_resolution` produces elementary singularities after finitely many blowups, preserving infinitude of the family. The charts support analytic dynamics even at boundary points of the physical region.
3. **Compactness.** `Hausdorff.orbitInvariant` takes limits of parametrized trajectories in a common compact set. The speed bound and the differential equation give a complete solution through each point of the limiting set. No global completeness assumption on the ambient field is needed. Persistence of transverse crossings forces each regular point of the limit to have just one local orbit arc. Cone estimates exclude sufficiently small periodic and homoclinic orbits near a remaining vertex. If there were infinitely many connecting arcs, a subsequence of their closures would shrink to a vertex, violating these estimates.
4. **Exceptional limits.** `Hausdorff.periodic_or_graph` leaves a periodic orbit or a finite graph. An analytic section return excludes a regular periodic limit of distinct isolated cycles. `Surface.infinite_implies_graph` gives the graph on the resolved surface. Its edges are disjoint regular trajectories tending to equilibria in both time directions. The two endpoints can coincide.

## How a graph gives isolated fixed points

`Surface.GraphLimit.itinerary` chooses transverse sections on the incoming and outgoing tails at each vertex. Exits from small vertex neighbourhoods determine a successor for each edge. An ultrafilter extending the tail filter of the sequence fixes the choices of sides and successors simultaneously. Finiteness of the edge set supplies a closed itinerary.

`Surface.Gate.regular_map` gives an analytic passage of positive slope along a regular edge. At vertices, `Surface.elementaryWords` reduces the passage to scalar results at rational saddles and saddle-nodes. The irrational saddle passage is included in the reduction. Analytic continuation between sections gives changes of marking with nonzero slope. `Saddle.Coordinates.sector_word` uses the adapted first exit. `SaddleNode.Window.sector` uses a first integral and a passage germ and its inverse. Reflections and time reversal cover the other incident directions.

The geometric proof takes a different route from the nested family of §8.1 and the full gate interval of Lemma 8.14. It uses single crossings directly. The scalar word is a single germ on a positive interval. Physical trajectories realizing it are required locally around the selected cycle crossings. `Surface.Patch.Window.tracks` proves this by perturbing confined arcs. These local realizations compose and stay in any prescribed open neighbourhood of the corresponding cycle. Thus `Surface.Gate.Tracks.isolation` turns isolation of each cycle into isolation of its fixed point.

`Surface.GraphLimit.isolated_return_word` gives isolated fixed points arbitrarily close to zero. This contradicts `ReturnMap.Word.admissible_trichotomy`, which gives eventual equality to the identity or strict displacement of one sign. The resulting reduction to elementary passages is `dulacFiniteness_of_elementaryWords`. [Finiteness.lean](../Dulac/Finiteness.lean) discharges its hypothesis with `Surface.elementary_local_words` and concludes `dulac_finiteness`.

## Reused proofs

[Jordan.lean](../Dulac/Geometry/Jordan.lean) transports the two-component theorem from [JordanPick](https://github.com/rkirov/jordan_pick/tree/7905cd4c75038b823a8204e5474996905dd50800) to product coordinates. The [analytic flow modules](../Dulac/Flow) adapt Alex Gerko’s FourCycles code from the H(2) project. See the [FourCycles license](FourCycles-LICENSE.txt).
