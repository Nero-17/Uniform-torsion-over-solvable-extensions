import ExactJoinLie19Effective

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas

theorem approximate_closed_component
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ) (f : MvPolynomial σ ℤ)
    {p : ℕ} [Fact p.Prime] (x : σ → ℤ_[p]) {c t : ℕ} (hc : 0 < c)
    (hx : ∀ a ∈ F, valueAt x a = 0)
    (hq : (p : ℤ_[p])^(20 * greenbergPrecision (q :: F) * c * (t+1)) ∣ valueAt x q)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ intEval x f) :
    ∃ y : σ → ℤ_[p], (∀ i, (p : ℤ_[p])^(20*c*(t+1)) ∣ y i - x i) ∧
      valueAt y q = 0 ∧ (∀ a ∈ F, valueAt y a = 0) ∧
      (∀ k ≤ t+1, (p : ℤ_[p])^k ∣ intEval y f ↔ (p : ℤ_[p])^k ∣ intEval x f) ∧
      ¬ (p : ℤ_[p])^(t+1) ∣ intEval y f := by
  have hsol := (greenbergPrecision_spec (q :: F)).2 p (20*c*(t+1)) (by positivity) x
  obtain ⟨y, near, hy⟩ := hsol (by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · rw [h, show greenbergPrecision (q :: F) * (20*c*(t+1)) =
          20 * greenbergPrecision (q :: F) * c * (t+1) by ring]
      exact hq
    · rw [hx a h]
      exact dvd_zero _)
  have le : t+1 ≤ 20*c*(t+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have eqv : ∀ k ≤ t+1, (p : ℤ_[p])^k ∣ intEval y f ↔ (p : ℤ_[p])^k ∣ intEval x f := by
    intro k hk
    have hd := (pow_dvd_pow (p : ℤ_[p]) (hk.trans le)).trans (intEval_close f _ x y near)
    constructor
    · intro h
      simpa using dvd_sub h hd
    · intro h
      simpa using dvd_add hd h
  exact ⟨y, near, hy q (by simp), fun a ha => hy a (List.mem_cons_of_mem _ ha),
    eqv, fun h => hf ((eqv _ le_rfl).mp h)⟩

end Q473Plus.Lie.Grid
