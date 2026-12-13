module

public import Dulac
meta import Lean.Util.FoldConsts
meta import Lean.Util.Path

@[expose] public section

/-!
Independently spell out Theorem 1.1. The test uses no definitions
from the project for the field, trajectory, isolation or finiteness.
-/

namespace StatementCheck

private def orbit (P Q : MvPolynomial (Fin 2) ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ,
    (∀ t, HasDerivAt γ
      (MvPolynomial.eval ![(γ t).1, (γ t).2] P, MvPolynomial.eval ![(γ t).1, (γ t).2] Q) t) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, γ (t + T) = γ t) ∧
    (∃ a b : ℝ, γ a ≠ γ b) ∧ Set.range γ = S

private def statement : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) ℝ,
    {S : Set (ℝ × ℝ) | orbit P Q S ∧
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ S ⊆ U ∧
        ∀ S', orbit P Q S' → S' ⊆ U → S' = S}.Finite

example : statement = Dulac.DulacFiniteness := rfl

example : statement := Dulac.dulac_finiteness

end StatementCheck

/-!
Import proof bodies and private declarations. Starting from every
project declaration, visit each reachable constant once. The independent
statement check and `#print axioms` also use the elaborator's own environment.
-/

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Dulac }] {} (level := .private)
  forEachModuleInDir "Dulac" fun relative => do
    let moduleName := `Dulac ++ relative
    unless env.header.moduleNames.contains moduleName do
      throwError "Project module {moduleName} is missing from the audit"
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut declarations : Nat := 0
  let mut pending : Array Name := #[]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !(`Dulac).isPrefixOf m then continue
    modules := modules + 1
    for n in data.constNames do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      pending := pending.push n
  let mut visited : NameSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if ci.isAxiom && !(allowed.contains n) then
      throwError "Unexpected axiom {n}"
    for dependency in ci.getUsedConstantsAsSet do
      unless visited.contains dependency do
        pending := pending.push dependency
  if modules == 0 || theorems == 0 then
    throwError "No Dulac theorems found"
  logInfo m!"Checked {declarations} declarations ({theorems} theorems) in {modules} modules."
  let mainName := ``Dulac.dulac_finiteness
  let some ci := env.find? mainName | throwError "The unconditional theorem is missing"
  unless ci.isTheorem && ci.levelParams.isEmpty do
    throwError "{mainName} must be a theorem with no universe parameters"
  liftTermElabM do
    unless ← Meta.isDefEq ci.type (mkConst ``Dulac.DulacFiniteness) do
      throwError "Unexpected conclusion or extra hypotheses in {mainName}"
  logInfo "The unconditional finiteness theorem matches the independent statement."

#print Dulac.DulacFiniteness
#print axioms Dulac.dulac_finiteness
