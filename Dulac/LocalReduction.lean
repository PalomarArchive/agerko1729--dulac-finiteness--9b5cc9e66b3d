module

public import Dulac.Dynamics.DulacWords
public import Dulac.ReturnMap.Realization

@[expose] public section

namespace Dulac

/-- All remaining analytic inputs concern isolated diagonal singularities in
the plane. There are no hypotheses on resolution, itinerary, composition,
coefficients, or nonoscillation of the return map. -/
theorem dulacFiniteness_of_elementaryWords (h : Surface.ElementaryWords) : DulacFiniteness :=
  Surface.dulacFiniteness_of_balanced h ReturnMap.Word.balanced_representations

end Dulac
