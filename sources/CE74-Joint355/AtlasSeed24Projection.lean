import AtlasSeed23Edge

namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query

variable {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (w : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (w j))
    (chart : ∀ j, Query K (Fin (w j)))
    {W : ℕ → Type*} (p : ∀ j, W (j+1) → W j)
    (coord : ∀ j, W j → Fin (w j) → Ω)

theorem seed24Projection
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, coord j t = x)
    (separates : ∀ j, Function.Injective (coord j))
    (base : ∀ j u b, coord j (p j u) (slots j (.inl b)) =
      coord (j+1) u (slots (j+1) (.inl b)))
    (tail : ∀ j u (k : Fin j) r, coord j (p j u) (slots j (.inr (k,r))) =
      coord (j+1) u (slots (j+1) (.inr (k.succ,r)))) :
    (∀ j x t, holds id (chart j) x → coord j t = x →
      ∀ y, x = y ∘ seed23Forget w slots j → holds id (chart (j+1)) y →
        ∃ u, coord (j+1) u = y ∧ p j u = t) ∧
    (∀ j x t, holds id (chart j) x → coord j t = x →
      ∀ u, p j u = t → ∃ y, x = y ∘ seed23Forget w slots j ∧
        holds id (chart (j+1)) y ∧ coord (j+1) u = y) := by
  have project (j : ℕ) (u : W (j+1)) :
      coord j (p j u) = coord (j+1) u ∘ seed23Forget w slots j := by
    funext i
    obtain ⟨v,rfl⟩ := (slots j).surjective i
    simp only [Function.comp_apply, seed23Forget, Equiv.symm_apply_apply]
    rcases v with b | ⟨k,r⟩
    · exact base j u b
    · exact tail j u k r
  constructor
  · intro j x t _ ht y e hy
    obtain ⟨u,hu⟩ := (image (j+1) y).mp hy
    refine ⟨u,hu,separates j ?_⟩
    rw [project, hu, ht, e]
  · intro j x t _ ht u hu
    refine ⟨coord (j+1) u, ?_, (image (j+1) _).mpr ⟨u,rfl⟩, rfl⟩
    exact ht.symm.trans ((congrArg (coord j) hu.symm).trans (project j u))

#print axioms seed24Projection
end Q473Plus.Effect.FiniteProof.Project19
