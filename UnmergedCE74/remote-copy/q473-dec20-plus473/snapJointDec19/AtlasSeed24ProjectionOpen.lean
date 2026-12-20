import AtlasSeed23Edge

namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query

variable {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (w : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (w j))
    (chart : ∀ j, Query K (Fin (w j)))
    {W : ℕ → Type*} (p : ∀ j, W (j+1) → W j)
    {G : ℕ → Type*} (forget : ∀ j, G (j+1) → G j)
    (underlying : ∀ j, G j → W j)
    (coord : ∀ j, G j → Fin (w j) → Ω)

def seed24RepOpen (j : ℕ) (x : Fin (w j) → Ω) (t : W j) : Prop :=
  ∃ v, coord j v = x ∧ underlying j v = t

theorem seed24ProjectionOpen
    (n : ℕ) (V : ∀ j, Set (W j))
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, coord j t = x)
    (separates : ∀ j v v', coord j v = coord j v' → underlying j v = underlying j v')
    (commutes : ∀ j u, p j (underlying (j+1) u) = underlying j (forget j u))
    (extend : ∀ j < n, ∀ v,
      (∃ u, u ∈ V (j+1) ∧ p j u = underlying j v) →
      ∃ r, forget j r = v ∧ underlying (j+1) r ∈ V (j+1))
    (base : ∀ j u b, coord j (forget j u) (slots j (.inl b)) =
      coord (j+1) u (slots (j+1) (.inl b)))
    (tail : ∀ j u (k : Fin j) r, coord j (forget j u) (slots j (.inr (k,r))) =
      coord (j+1) u (slots (j+1) (.inr (k.succ,r)))) :
    (∀ j x t, holds id (chart j) x → seed24RepOpen w underlying coord j x t →
      ∀ y, holds id (seed23Edge (K := K) w slots j) (Sum.elim y x) →
        holds id (chart (j+1)) y →
        ∃ u, seed24RepOpen w underlying coord (j+1) y u ∧ p j u = t) ∧
    (∀ j < n, ∀ x t, holds id (chart j) x → seed24RepOpen w underlying coord j x t →
      (∃ u, u ∈ V (j+1) ∧ p j u = t) →
      ∃ y u, holds id (seed23Edge (K := K) w slots j) (Sum.elim y x) ∧
        holds id (chart (j+1)) y ∧ seed24RepOpen w underlying coord (j+1) y u ∧
        p j u = t ∧ u ∈ V (j+1)) := by
  have project (j : ℕ) (u : G (j+1)) :
      coord j (forget j u) = coord (j+1) u ∘ seed23Forget w slots j := by
    funext i
    obtain ⟨v,rfl⟩ := (slots j).surjective i
    simp only [Function.comp_apply, seed23Forget, Equiv.symm_apply_apply]
    rcases v with b | ⟨k,r⟩
    · exact base j u b
    · exact tail j u k r
  constructor
  · intro j x t _ ht y he hy
    have e := (seed23Edge_spec w slots j y x).mp he
    obtain ⟨u,hu⟩ := (image (j+1) y).mp hy
    obtain ⟨v,hv,htv⟩ := ht
    refine ⟨underlying (j+1) u,⟨u,hu,rfl⟩,(commutes j u).trans
      ((separates j (forget j u) v ?_).trans htv)⟩
    rw [project, hu, hv, e]
  · intro j hj x t _ ht h
    obtain ⟨v,hv,htv⟩ := ht
    obtain ⟨u,hm,hu⟩ := h
    obtain ⟨r,hr,hr'⟩ := extend j hj v ⟨u,hm,hu.trans htv.symm⟩
    refine ⟨coord (j+1) r, underlying (j+1) r, ?_, (image (j+1) _).mpr ⟨r,rfl⟩,
      ⟨r,rfl,rfl⟩, (commutes j r).trans ((congrArg (underlying j) hr).trans htv), hr'⟩
    apply (seed23Edge_spec w slots j _ _).mpr
    exact hv.symm.trans ((congrArg (coord j) hr.symm).trans (project j r))

#print axioms seed24ProjectionOpen
end Q473Plus.Effect.FiniteProof.Project19
