import GenericActual

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas

theorem closed_return_2108
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ) (f : MvPolynomial σ ℤ)
    {p : ℕ} [Fact p.Prime] (x : σ → ℤ_[p]) {c t : ℕ} (hc : 0 < c)
    (hx : ∀ a ∈ F, valueAt x a = 0)
    (hq : (p : ℤ_[p])^(20 * greenbergPrecision (q :: F) * c * (t+1)) ∣ valueAt x q)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ intEval x f)
    {W ι : Type} (test : W → ι → MvPolynomial σ ℤ)
    (bounds : W → ℕ → Prop)
    (child : ∀ y : σ → ℤ_[p], valueAt y q = 0 → (∀ a ∈ F, valueAt y a = 0) →
      (¬ (p : ℤ_[p])^(t+1) ∣ intEval y f) →
      ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
        ∀ i, (p : ℤ_[p])^(10*s + 2*s) ∣ intEval y (test w i)) :
    ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
      ∀ i, (p : ℤ_[p])^(10*s + 2*s) ∣ intEval x (test w i) := by
  obtain ⟨y, near, hq', hy, _, hf'⟩ :=
    approximate_closed_component F q f x hc hx hq hf
  obtain ⟨w, s, hs, hb, he⟩ := child y hq' hy hf'
  refine ⟨w, s, hs, hb, fun i => ?_⟩
  have le : 10*s + 2*s ≤ 20*c*(t+1) := by
    rw [Nat.mul_assoc 20 c (t+1)]
    omega
  have hd := (pow_dvd_pow (p : ℤ_[p]) le).trans
    (intEval_close (test w i) _ x y near)
  simpa using dvd_sub (he i) hd

end Q473Plus.Lie.Grid
