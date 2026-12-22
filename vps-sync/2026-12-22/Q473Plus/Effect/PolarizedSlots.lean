import Q473Plus.Effect.PolarizedFamily
import Q473Plus.Effect.HilbertOrbit
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {r m n p l s b : ℕ}

theorem polarized_slots (c : R → k) (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (a : Fin l → Formula (R ⊕ Fin p) (Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R (Fin b ⊕ Fin p)) (x : Fin p → Ω)
    (pass : holds c (polarizedFamily one d power e mark origin variety graph a g divisorChart) x) :
    normalized (x ∘ origin) ∧ ∀ i, normalized (x ∘ mark i) := by
  have h := ((polarizedFamily_spec c one d power e mark origin variety graph a g divisorChart x).mp pass).1
  rw [markedFamily,holds,familyLevel,holds,realize_spec,Function.comp_id] at h
  have hh := h.2.1
  simp only [markedTorsion,holds,onPoint_spec,eachQuery_spec] at hh
  exact ⟨hh.1.1.1,fun i => (hh.2 i).1.1⟩
end Q473Plus.Effect.Atlas.Query

