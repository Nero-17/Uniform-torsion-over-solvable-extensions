import ResidueLift

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas

/-- Lift the closed stratum, preserving every integral test polynomial
at output precision, including the nonvanishing test at depth t+1. -/
theorem lift_closed_stratum_residue
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ)
    (p : ℕ) [Fact p.Prime] (c t : ℕ) (hc : 0 < c)
    (x : σ → ZMod (p ^ (greenbergPrecision (q :: F) * (20*c*(t+1)))))
    (hx : ∀ a ∈ q :: F, PadicInt.toZModPow (greenbergPrecision (q :: F) * (20*c*(t+1)))
      (valueAt (fun i => ((x i).val : ℤ_[p])) a) = 0) :
    ∃ y : σ → ℤ_[p], valueAt y q = 0 ∧ (∀ a ∈ F, valueAt y a = 0) ∧
      (∀ i, PadicInt.toZModPow (20*c*(t+1)) (y i) =
        ((x i).val : ZMod (p^(20*c*(t+1))))) ∧
      (∀ f : MvPolynomial σ ℤ, ∀ k ≤ 20*c*(t+1),
        PadicInt.toZModPow k (intEval y f) =
          PadicInt.toZModPow k (intEval (fun i => ((x i).val : ℤ_[p])) f)) ∧
      (∀ f : MvPolynomial σ ℤ,
        PadicInt.toZModPow (t+1) (intEval (fun i => ((x i).val : ℤ_[p])) f) ≠ 0 →
        PadicInt.toZModPow (t+1) (intEval y f) ≠ 0) := by
  obtain ⟨y, hy, hz⟩ := greenberg_residue_lift (q :: F) p (20*c*(t+1))
    (by positivity) x hx
  have near : ∀ i, (p : ℤ_[p])^(20*c*(t+1)) ∣ y i - ((x i).val : ℤ_[p]) := by
    intro i
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero, map_natCast]
    exact hy i
  have keep : ∀ f : MvPolynomial σ ℤ, ∀ k ≤ 20*c*(t+1),
      PadicInt.toZModPow k (intEval y f) =
        PadicInt.toZModPow k (intEval (fun i => ((x i).val : ℤ_[p])) f) := by
    intro f k hk
    have hd := (pow_dvd_pow (p : ℤ_[p]) hk).trans
      (intEval_close f (20*c*(t+1)) (fun i => ((x i).val : ℤ_[p])) y near)
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero] at hd
    exact hd
  refine ⟨y, hz q (by simp), fun a ha => hz a (List.mem_cons_of_mem _ ha), hy, keep, ?_⟩
  intro f hf
  rw [keep f (t+1) (Nat.le_mul_of_pos_left _ (by positivity))]
  exact hf

end Q473Plus.Lie.Grid
