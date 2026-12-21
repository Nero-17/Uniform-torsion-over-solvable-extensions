import Q473Plus.GeometricMarkings

namespace Q473Plus.Cad

theorem affine_fixed_iso2970
    {K A B C D Γ : Type*} [Field K]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (i : A →ₐ[K] C) (j : B →ₐ[K] D)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (s : Γ → C ≃ₐ[K] C) (t : Γ → D ≃ₐ[K] D)
    (fixA : ∀ c, (∀ σ, s σ c = c) ↔ ∃ a, i a = c)
    (fixB : ∀ d, (∀ σ, t σ d = d) ↔ ∃ b, j b = d)
    (F : D ≃ₐ[K] C)
    (gal : ∀ σ d, s σ (F d) = F (t σ d)) :
    ∃! E : B ≃ₐ[K] A,
      (∀ b, i (E b) = F (j b)) ∧
      (∀ a, j (E.symm a) = F.symm (i a)) := by
  have forward (b : B) : ∃ a, i a = F (j b) := by
    apply (fixA _).mp
    intro σ
    rw [gal, (fixB (j b)).mpr ⟨b, rfl⟩ σ]
  choose f hf using forward
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply hj
      apply F.injective
      rw [← hf, ← hf, h]
    · intro a
      have fixed : ∀ σ, t σ (F.symm (i a)) = F.symm (i a) := by
        intro σ
        apply F.injective
        rw [← gal, F.apply_symm_apply, (fixA (i a)).mpr ⟨a, rfl⟩ σ]
      obtain ⟨b, hb⟩ := (fixB _).mp fixed
      exact ⟨b, hi ((hf b).trans ((congrArg F hb).trans (F.apply_symm_apply _)))⟩
  let E : B ≃ₐ[K] A :=
    { Equiv.ofBijective f bij with
      map_mul' := by
        intro x y
        apply hi
        change i (f (x * y)) = i (f x * f y)
        simp only [hf, map_mul]
      map_add' := by
        intro x y
        apply hi
        change i (f (x + y)) = i (f x + f y)
        simp only [hf, map_add]
      commutes' := by
        intro r
        apply hi
        change i (f (algebraMap K B r)) = i (algebraMap K A r)
        rw [hf, j.commutes, F.commutes, i.commutes] }
  have readback (b : B) : i (E b) = F (j b) := hf b
  refine ⟨E, ⟨readback, ?_⟩, ?_⟩
  · intro a
    apply F.injective
    rw [← readback, E.apply_symm_apply, F.apply_symm_apply]
  · intro e he
    exact AlgEquiv.ext fun b => hi ((he.1 b).trans (readback b).symm)

end Q473Plus.Cad
