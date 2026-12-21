import SearchChart
import SearchDerived
import SearchRules

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k Ω α I : Type} [Field k] [Field Ω] [Algebra k Ω]
  [DecidableEq α] [Encodable α] {p r : ℕ}

theorem chartSeed90 (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p)) (tag : I → α)
    (P : I → Type) (x : I → Fin p → Ω) (v : ∀ i, P i → Fin r → Ω)
    (sep : ∀ i y z, y ≠ z → ∃ j, v i y j ≠ v i z j)
    (hit : ∀ i y, Atlas.Query.holds c (chart (tag i)) (Sum.elim (v i y) (x i)))
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d)) :
    ∀ i m, (Fin m ↪ P i) →
      m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag i) (trees i)).val ∧
      ∀ d : ℕ, solve (fibreLeaf one (chart (tag i)) d) = true → m ≤ d := by
  intro i m points
  have inj : Function.Injective (v i) := by
    intro y z eq
    by_contra ne
    obtain ⟨j,hj⟩ := sep i y z ne
    exact hj (congrFun eq j)
  have occ : chartOccurs c chart Ω (tag i) m :=
    ⟨x i, v i ∘ points, inj.comp points.injective, fun j => hit i (points j)⟩
  constructor
  · exact checkedPlans (parseCode (chartCheck one solve chart))
      (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
      (tag i) (trees i) m occ
  · intro d ok
    exact fibreLeaf_sound c one ho solve hs (chart (tag i)) d ok (x i)
      (v i ∘ points) (inj.comp points.injective) (fun j => hit i (points j))

end Q473Plus.Effect.FiniteProof
