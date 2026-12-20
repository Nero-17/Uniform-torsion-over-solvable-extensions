import SearchLift21Card
import SearchLift21Total
import SearchLift21Child
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Project19

theorem four21 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s : ℕ}
    (d : ℕ) (dom : Query K (Fin p)) (l : Query K (Fin r ⊕ Fin s))
    (π : Fin s → Fin p) (g child : Query K (Fin r ⊕ Fin p))
    (degree : ∀ u : Fin s → Ω, Finite {y : Fin r → Ω // holds id l (Sum.elim y u)} ∧
      Nat.card {y : Fin r → Ω // holds id l (Sum.elim y u)} ≤ d)
    (graph : ∀ x : Fin p → Ω, holds id dom x →
      ∃! y : Fin r → Ω, holds id g (Sum.elim y x))
    (image : ∀ (x : Fin p → Ω) (y : Fin r → Ω), holds id g (Sum.elim y x) →
      holds id dom x ∧ holds id l (Sum.elim y (x ∘ π)) ∧ holds id child (Sum.elim y x)) :
    ∀ q ∈ liftTests d dom l π g child, holds id q (Empty.elim : Empty → Ω) := by
  intro q hq
  simp only [liftTests,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact card21 d l fun u => (lifts_card _ d).mpr (degree u)
  · exact total21 dom g fun x hx => (graph x hx).exists
  · apply card21
    rintro x ⟨f,hi,hf⟩
    have h := graph x (image x _ (hf 0)).1
    exact (by decide : (0 : Fin 2) ≠ 1) (hi (h.unique (hf 0) (hf 1)))
  · exact child21 l π g child fun x y h => (image x y h).2

#print axioms four21
end Q473Plus.Effect.FiniteProof.Lift19
