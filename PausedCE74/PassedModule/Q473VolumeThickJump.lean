import Mathlib
open Module Filter
namespace Q473Plus.Cad

variable {Vnext Vprev : Type} [AddCommGroup Vnext] [Module ℂ Vnext]
    [AddCommGroup Vprev] [Module ℂ Vprev]

theorem volumeThickJump [FiniteDimensional ℂ Vnext] [FiniteDimensional ℂ Vprev]
    (t : Vnext →ₗ[ℂ] Vprev) (onto : Function.Surjective t) :
    (finrank ℂ Vnext : ℝ) - (finrank ℂ Vprev : ℝ) =
      (finrank ℂ (LinearMap.ker t) : ℝ) := by
  have h := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
  have hr := congrArg (fun n : ℕ => (n : ℝ)) h
  rw [Nat.cast_add] at hr
  linarith only [hr]

theorem volumeThickTransitionOnto {A : Type} [AddCommGroup A] [Module ℂ A]
    (prev : A →ₗ[ℂ] Vprev) (next : A →ₗ[ℂ] Vnext)
    (t : LinearMap.range next →ₗ[ℂ] LinearMap.range prev)
    (comm : ∀ a, t (next.rangeRestrict a) = prev.rangeRestrict a) :
    Function.Surjective t := by
  rintro ⟨_, a, rfl⟩
  exact ⟨next.rangeRestrict a, comm a⟩

theorem volumeThickJumpEventually
    {V : ℕ → ℕ → Type} [∀ j k, AddCommGroup (V j k)] [∀ j k, Module ℂ (V j k)]
    [∀ j k, FiniteDimensional ℂ (V j k)]
    (j : ℕ) (t : ∀ k, V (j+1) k →ₗ[ℂ] V j k)
    (onto : ∀ᶠ k in atTop, Function.Surjective (t k))
    (main : ℕ → ℝ)
    (kernel : ∀ᶠ k in atTop, (finrank ℂ (LinearMap.ker (t k)) : ℝ) = main k) :
    ∀ᶠ k in atTop, (finrank ℂ (V (j+1) k) : ℝ) - (finrank ℂ (V j k) : ℝ) = main k := by
  filter_upwards [onto, kernel] with k hk he
  exact (volumeThickJump (t k) hk).trans he

end Q473Plus.Cad
