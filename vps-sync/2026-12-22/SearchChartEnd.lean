import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query

variable {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))

inductive ChartTree (Ω : Type) [Field Ω] [Algebra k Ω] : α → Prop where
  | terminal (a : α) (d : ℕ)
      (small : ∀ x : Fin p → Ω,
        let Y := {v : Fin r → Ω // holds c (chart a) (Sum.elim v x)}
        Finite Y ∧ Nat.card Y ≤ d) : ChartTree Ω a
  | partition (a l b : α)
      (cover : ∀ x : Fin p → Ω, ∀ z : Fin r → Ω, holds c (chart a) (Sum.elim z x) →
        holds c (chart l) (Sum.elim z x) ∨ holds c (chart b) (Sum.elim z x))
      (left : ChartTree Ω l) (right : ChartTree Ω b) : ChartTree Ω a

include ho correct in
theorem chart_terminates {a : α} (tree : ChartTree c chart Ω a) :
    ∃ n, Derives (readPlans (parseCode (chartCheck one solve chart))) (a,n) := by
  induction tree with
  | terminal x d small =>
    exact fibreLeaf_tree c one ho solve correct _ x (chart x) d rfl small
  | partition x l b cov _ _ ih₁ ih₂ =>
    apply emit_code _ x (.split l b) 0
    · exact (correct _).mpr ((splitQuery_spec c one ho _ _ _).mpr cov)
    · intro y hy
      simp [plans,Machine.support] at hy
      rcases hy with rfl | rfl
      · exact ih₁
      · exact ih₂

include ho correct in
theorem chart_finished {K : Type} [Field K] (F : Payload.GeometricFamily K)
    (a : α) (root : ∀ m, F.occurs m → chartOccurs c chart Ω a m)
    (tree : ChartTree c chart Ω a) :
    Degree.familyBound F (bound (readPlans (parseCode (chartCheck one solve chart))) a
      (chart_terminates c one ho solve correct chart tree)).val :=
  chart_result c one ho solve correct chart F a root _

#print axioms chart_finished
end Q473Plus.Effect.FiniteProof
