import AtlasStrat23ClosedFibre

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K B T : Type} [Field K]

theorem childFibreDrop (E H : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily (E ++ H) g)) {s : ℕ}
    (small : s < (size (chartFamily E g)).1)
    (irr : ∀ b ∈ (chartFamily (E ++ H) g).base,
      IrreducibleSpace ↥((chartFamily E g).π ⁻¹' {b}))
    (dim : ∀ b ∈ (chartFamily (E ++ H) g).base,
      topologicalKrullDim ↥((chartFamily E g).π ⁻¹' {b}) ≤ s)
    (proper : ∀ b ∈ (chartFamily (E ++ H) g).base,
      ∃ x : ↥((chartFamily E g).π ⁻¹' {b}), x.val ∉ Set.range (cutMap E H g)) :
    (size (chartFamily (E ++ H) g)).1 < (size (chartFamily E g)).1 ∧
      Prod.Lex (· < ·) (· < ·) (size (chartFamily (E ++ H) g)) (size (chartFamily E g)) := by
  letI := cutMapClosed E H g
  refine closedFibreDrop (G := chartFamily E g) (H := chartFamily (E ++ H) g)
    (cutMap E H g) (𝟙 (chartFamily E g).B) ?_ h small irr dim proper
  exact (cutMapSquare E H g).trans (Category.comp_id (chartFamily (E ++ H) g).π).symm

#print axioms childFibreDrop
end Q473Plus.Effect.FiniteProof.Strat23Support
