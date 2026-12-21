import Q473VolumePrincipalSupport

open Module
namespace Q473Plus.Cad

theorem volumeSupportLocalSep {A V W Z J H : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup H] [Module ℂ H]
    (F : J → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (nextMap : A →ₗ[ℂ] V) (t : LinearMap.range nextMap →ₗ[ℂ] W)
    (principal : LinearMap.ker t →ₗ[ℂ] H)
    (restrict : LinearMap.ker t →ₗ[ℂ] Z)
    (chart : ∀ j, V →ₗ[ℂ] F j) (bad : J → Prop)
    (separate : ∀ a : A, (∀ j, chart j (nextMap a) = 0) → nextMap a = 0)
    (off : ∀ j, ¬ bad j → ∀ x : LinearMap.ker t,
      principal x = 0 → chart j x.val.val = 0)
    (onSupport : ∀ j, bad j → ∀ x : LinearMap.ker t,
      principal x = 0 → restrict x = 0 → chart j x.val.val = 0) :
    ∀ x, principal x = 0 → restrict x = 0 → x = 0 := by
  intro x hp hr
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val = 0
  obtain ⟨a, ha⟩ := x.val.property
  rw [← ha]
  apply separate
  intro j
  rw [ha]
  by_cases hj : bad j
  · exact onSupport j hj x hp hr
  · exact off j hj x hp

theorem volumeSupportLocalUpper {A V W Z J H : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (F : J → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (nextMap : A →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range nextMap)]
    (t : LinearMap.range nextMap →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (restrict : LinearMap.ker t →ₗ[ℂ] Z)
    (chart : ∀ j, V →ₗ[ℂ] F j) (bad : J → Prop)
    (separate : ∀ a : A, (∀ j, chart j (nextMap a) = 0) → nextMap a = 0)
    (off : ∀ j, ¬ bad j → ∀ x : LinearMap.ker t,
      principal x = 0 → chart j x.val.val = 0)
    (onSupport : ∀ j, bad j → ∀ x : LinearMap.ker t,
      principal x = 0 → restrict x = 0 → chart j x.val.val = 0) :
    (finrank ℂ (LinearMap.range nextMap) : ℝ) - finrank ℂ W ≤
      (d : ℝ) * finrank ℂ H + finrank ℂ Z :=
  volumePrincipalSupportUpper t onto d principal restrict
    (volumeSupportLocalSep F nextMap t principal restrict chart bad separate off onSupport)

end Q473Plus.Cad
