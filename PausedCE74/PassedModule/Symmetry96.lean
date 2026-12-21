import SamplesGraphBase65

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query

theorem chartCoordinateSeparation96 {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p r m : ℕ} {c : R → k} {chart : α → Query R (Fin r ⊕ Fin p)} {a : α}
    (h : chartOccurs c chart Ω a m) :
    ∃ (x : Fin p → Ω) (v : Fin m ↪ (Fin r → Ω)),
      (∀ b, holds c (chart a) (Sum.elim (v b) x)) ∧
      ∀ (l i : ℕ) (u : Fin l → Fin m) (q : Fin i → Fin l) (s t : Fin i),
        (u (q s) ≠ u (q t) ↔ ∃ j, v (u (q s)) j ≠ v (u (q t)) j) := by
  obtain ⟨x, v, sep, sat⟩ := h
  refine ⟨x, ⟨v, sep⟩, sat, ?_⟩
  intro l i u q s t
  constructor
  · intro ne
    by_contra hn
    apply ne
    apply sep
    funext j
    by_contra hj
    exact hn ⟨j, hj⟩
  · rintro ⟨j, hj⟩ eq
    exact hj (congrFun (congrArg v eq) j)

#print axioms chartCoordinateSeparation96
end Q473Plus.Effect.FiniteProof
