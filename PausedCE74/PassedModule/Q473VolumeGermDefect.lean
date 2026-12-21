import Q473VolumeThickJump
open Module
namespace Q473Plus.Cad

theorem volumeGermDefectJump
    {V W H : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (t : V →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (m : ℕ) (q errK errC : Polynomial ℝ)
    (base : (finrank ℂ H : ℝ) = q.eval (m : ℝ))
    (hk : (finrank ℂ (LinearMap.ker principal) : ℝ) = errK.eval (m : ℝ))
    (hc : (finrank ℂ ((Fin d → H) ⧸ LinearMap.range principal) : ℝ) =
      errC.eval (m : ℝ)) :
    (finrank ℂ V : ℝ) - (finrank ℂ W : ℝ) =
      (d : ℝ) * q.eval (m : ℝ) + (errK - errC).eval (m : ℝ) := by
  have hr := congrArg (fun n : ℕ => (n : ℝ)) principal.finrank_range_add_finrank_ker
  have hq := congrArg (fun n : ℕ => (n : ℝ))
    (LinearMap.range principal).finrank_quotient_add_finrank
  rw [Nat.cast_add] at hr
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.cast_add, Nat.cast_mul] at hq
  rw [volumeThickJump t onto, Polynomial.eval_sub, ← base, ← hk, ← hc]
  linarith only [hr, hq]

theorem volumeGermDefect_degree (r : ℕ) (errK errC : Polynomial ℝ)
    (hk : errK.degree < (r : WithBot ℕ)) (hc : errC.degree < (r : WithBot ℕ)) :
    (errK - errC).degree < (r : WithBot ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hk hc)

end Q473Plus.Cad
