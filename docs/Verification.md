# Verification record

The Windows verification run used Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the package revisions in
[lake-manifest.json](../lake-manifest.json). The
[verification script](../scripts/Verify.ps1) completed with `-Nanoda`
and exit code 0.

| Check | Result |
| --- | --- |
| `lake build Dulac Challenge Solution` | Passed |
| Independent statement of Theorem 1.1 | Definitionally equal to the target and proved by `Dulac.dulac_finiteness` |
| Transitive axiom audit | Passed for 7,257 declarations, including 4,997 theorems, in 373 project modules |
| Unit circle example | Passed |
| Equivalence with Hausdorff isolation | Passed |
| Fresh Lean kernel replay | Accepted |
| Independent Nanoda kernel | Accepted the same export |

The only axioms of the main theorem are `propext`, `Classical.choice`
and `Quot.sound`. The export contained exactly these three axiom
declarations. Nanoda was configured to reject any other axiom.
The [separate quadratic check](../examples/Quadratic.lean) also passed
with the neighbouring FourCycles library on the search path.

The [challenge](../Challenge.lean) and [solution](../Solution.lean)
declare the same statement, `Dulac.Palomar.finiteness`. The challenge
template contains an intentional `sorry`. Neither the solution nor
the proof library imports it. A separate `#print axioms` check of the
solution reported only the three axioms listed above. The build also
reported two unused section variable warnings in private lemmas in
`Dulac.Flow.GermFlow`.

## Proof export

The selected declaration was `Dulac.dulac_finiteness`. Its type is
`Dulac.DulacFiniteness`, with no additional arguments. The export
includes the transitive dependencies needed for replay. The checks
were run on the following file.

| Property | Value |
| --- | --- |
| Local path | `.lake/build/dulac_finiteness.ndjson` |
| Size | 626,952,012 bytes |
| SHA-256 | `e5d30d00827ee021a784231454f5c396d38ed92e5182f488d14e21795e52952d` |

The hash identifies this particular export. The portable source archive
omits generated build products. See the [build instructions](../README.md#build-and-verify)
to regenerate and check the export.
