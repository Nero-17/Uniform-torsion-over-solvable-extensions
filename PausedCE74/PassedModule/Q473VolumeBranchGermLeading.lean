import Q473VolumeBranchGermKernel

open Module
namespace Q473Plus.Cad

variable {J C : Type} {F : J → Type} [∀ j, CommRing (F j)] [∀ j, Module ℂ (F j)]
    (S : Submodule ℂ (∀ j, F j)) (tag : J → Option C) (c : C)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (t : V →ₗ[ℂ] W) (coeff : V →ₗ[ℂ] S)
    (target : W →ₗ[ℂ] LinearMap.range (volumeBranchRestriction S tag c))
    (inj : Function.Injective target)
    (comm : ∀ a, (target (t a)).val = volumeBranchRestriction S tag c (coeff a))

include inj comm in
theorem volumeTransitionGerm_iff (a : V) :
    a ∈ LinearMap.ker t ↔ ∀ j : {j // tag j = some c}, ∀ p : PrimeSpectrum (F j.val),
      algebraMap (F j.val) (Localization.AtPrime p.asIdeal) ((coeff a).val j.val) = 0 := by
  rw [← volumeBranchGermKernel_iff S tag c (coeff a), LinearMap.mem_ker,
    LinearMap.mem_ker, ← comm a]
  constructor
  · intro h
    rw [h, map_zero]
    rfl
  · intro h
    apply inj
    rw [map_zero]
    exact Subtype.ext h

include inj comm in
theorem volumeTransitionGerm_leading [FiniteDimensional ℂ V]
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (d : ℕ) (principal : V →ₗ[ℂ] (Fin d → H))
    (lift : ∀ b : Fin d → H, ∃ a : V, principal a = b ∧
      ∀ j : {j // tag j = some c}, ∀ p : PrimeSpectrum (F j.val),
        algebraMap (F j.val) (Localization.AtPrime p.asIdeal) ((coeff a).val j.val) = 0)
    (m : ℕ) (q err : Polynomial ℝ)
    (base : (finrank ℂ H : ℝ) = q.eval (m : ℝ))
    (small : (finrank ℂ (LinearMap.ker (principal.comp (LinearMap.ker t).subtype)) : ℝ) =
      err.eval (m : ℝ)) :
    (finrank ℂ (LinearMap.ker t) : ℝ) =
      (d : ℝ) * q.eval (m : ℝ) + err.eval (m : ℝ) := by
  have surj : Function.Surjective (principal.comp (LinearMap.ker t).subtype) := by
    intro b
    obtain ⟨a, ha, hz⟩ := lift b
    exact ⟨⟨a, (volumeTransitionGerm_iff S tag c t coeff target inj comm a).mpr hz⟩, ha⟩
  have hr := (principal.comp (LinearMap.ker t).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
  rw [← base, ← small, ← hr, Nat.cast_add, Nat.cast_mul]

end Q473Plus.Cad
