import Q473VolumeSupportLocalSep

open Module
namespace Q473Plus.Cad

theorem volumeKernelRetraction {E : Type} [AddCommGroup E] [Module ℂ E]
    (K : Submodule ℂ E) :
    ∃ p : E →ₗ[ℂ] K, ∀ x : K, p x.val = x := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.subtype (by first | exact LinearMap.ker_eq_bot.mpr K.subtype_injective | exact K.subtype_injective)
  refine ⟨p, ?_⟩
  intro x
  first | exact DFunLike.congr_fun hp x | exact hp x

theorem volumeKernelRestriction {E Z : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z] (K : Submodule ℂ E) (r : K →ₗ[ℂ] Z) :
    ∃ f : E →ₗ[ℂ] Z, ∀ x : K, f x.val = r x := by
  obtain ⟨p, hp⟩ := volumeKernelRetraction K
  exact ⟨r.comp p, fun x => congrArg r (hp x)⟩

theorem volumeSupportRetractUpper {A V W Z J H : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (F : J → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (nextMap : A →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range nextMap)]
    (t : LinearMap.range nextMap →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (r : LinearMap.ker principal →ₗ[ℂ] Z)
    (chart : ∀ j, V →ₗ[ℂ] F j) (bad : J → Prop)
    (separate : ∀ a : A, (∀ j, chart j (nextMap a) = 0) → nextMap a = 0)
    (off : ∀ j, ¬ bad j → ∀ x : LinearMap.ker principal, chart j x.val.val.val = 0)
    (onSupport : ∀ j, bad j → ∀ x : LinearMap.ker principal,
      r x = 0 → chart j x.val.val.val = 0) :
    (finrank ℂ (LinearMap.range nextMap) : ℝ) - finrank ℂ W ≤
      (d : ℝ) * finrank ℂ H + finrank ℂ Z := by
  obtain ⟨f, hf⟩ := volumeKernelRestriction (LinearMap.ker principal) r
  refine volumeSupportLocalUpper F nextMap t onto d principal f chart bad separate ?_ ?_
  · intro j hj x hx
    exact off j hj ⟨x, LinearMap.mem_ker.mpr hx⟩
  · intro j hj x hx hz
    apply onSupport j hj ⟨x, LinearMap.mem_ker.mpr hx⟩
    rw [← hf]
    exact hz

end Q473Plus.Cad

