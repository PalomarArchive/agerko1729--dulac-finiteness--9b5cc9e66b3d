module

public import Statement
public import Dulac.Finiteness

public section

namespace Dulac.Palomar

/-- Every real polynomial vector field in the plane has finitely many limit cycles. -/
theorem finiteness : Claim := by
  exact Dulac.dulac_finiteness

end Dulac.Palomar
