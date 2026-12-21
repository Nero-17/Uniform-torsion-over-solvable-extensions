import Q473VolumeGermDefect

open Module
namespace Q473Plus.Cad

theorem volumePrincipalExactHilbert
    {A B L N : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (principal : A →ₗ[ℂ] B) (left : L →ₗ[ℂ] A) (right : B →ₗ[ℂ] N)
    (inj : Function.Injective left) (onto : Function.Surjective right)
    (hl : LinearMap.range left = LinearMap.ker principal)
    (hr : LinearMap.range principal = LinearMap.ker right)
    (m : ℕ) (errK errC : Polynomial ℝ)
    (lk : (finrank ℂ L : ℝ) = errK.eval (m : ℝ))
    (nc : (finrank ℂ N : ℝ) = errC.eval (m : ℝ)) :
    (finrank ℂ (LinearMap.ker principal) : ℝ) = errK.eval (m : ℝ) ∧
    (finrank ℂ (B ⧸ LinearMap.range principal) : ℝ) = errC.eval (m : ℝ) := by
  have h := left.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj, finrank_bot, add_zero, hl] at h
  have g := right.quotKerEquivRange.finrank_eq
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at g
  constructor
  · rwa [h]
  · rw [hr, g]
    exact nc

theorem volumePrincipalExactJump
    {V W H L N : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (t : V →ₗ[ℂ] W) (ht : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (left : L →ₗ[ℂ] LinearMap.ker t) (right : (Fin d → H) →ₗ[ℂ] N)
    (inj : Function.Injective left) (onto : Function.Surjective right)
    (hl : LinearMap.range left = LinearMap.ker principal)
    (hr : LinearMap.range principal = LinearMap.ker right)
    (m : ℕ) (q errK errC : Polynomial ℝ)
    (base : (finrank ℂ H : ℝ) = q.eval (m : ℝ))
    (lk : (finrank ℂ L : ℝ) = errK.eval (m : ℝ))
    (nc : (finrank ℂ N : ℝ) = errC.eval (m : ℝ)) :
    (finrank ℂ V : ℝ) - (finrank ℂ W : ℝ) =
      (d : ℝ) * q.eval (m : ℝ) + (errK - errC).eval (m : ℝ) := by
  obtain ⟨hk, hc⟩ := volumePrincipalExactHilbert principal left right inj onto hl hr
    m errK errC lk nc
  exact volumeGermDefectJump t ht d principal m q errK errC base hk hc

end Q473Plus.Cad
