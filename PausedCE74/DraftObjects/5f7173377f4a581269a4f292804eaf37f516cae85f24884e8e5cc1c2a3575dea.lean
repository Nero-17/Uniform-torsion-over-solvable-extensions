import Q473Plus.Surface.Imaginary

namespace Q473Plus.Surface
open QuadraticAlgebra

theorem surface_signed_unit {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}
    (hp : 2 < p) (hD : IsUnit D) :
    ∃ x : (QuadraticAlgebra ℤ_[p] D 0)ˣ,
      x.val * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩ ∧
      x.val.norm = 1 ∧
      ∀ j : ℤ, IsUnit (x ^ j).val.re ∧
        (j = 0 → (x ^ j).val.im = 0) ∧
        (j ≠ 0 →
          (p : ℤ_[p]) ^ (multiplicity p j.natAbs + 1) ∣ (x ^ j).val.im ∧
          (x ^ j).val.im ∣ (p : ℤ_[p]) ^ (multiplicity p j.natAbs + 1)) := by
  obtain ⟨a, ha, hv, u, hu, he⟩ := quad_principal_exists hp hD
  have hs : a * star a = 1 := by
    rw [← algebraMap_norm_eq_mul_star, ha, map_one]
  let x : (QuadraticAlgebra ℤ_[p] D 0)ˣ :=
    ⟨a, star a, hs, (mul_comm _ _).trans hs⟩
  refine ⟨x, hv, ha, ?_⟩
  have hr := principal_real a ⟨u, he⟩
  have hi := fun (n : ℕ) (hn : n ≠ 0) =>
    principal_imaginary hp a ha ⟨u, hu, he⟩ hn
  have valPow (y : (QuadraticAlgebra ℤ_[p] D 0)ˣ) (n : ℕ) : (y ^ n).val = y.val ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (y ^ n).val * y.val = _
      rw [ih]
  intro j
  constructor
  · cases j with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, valPow]
      exact hr n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, valPow]
      change IsUnit ((star a) ^ (n+1)).re
      rw [← star_pow, re_star]
      simpa using hr (n+1)
  constructor
  · intro hj
    subst j
    simp
  intro hj
  cases j with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, valPow]
    exact hi n (fun he => hj (by subst n; rfl))
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, valPow]
    change (p : ℤ_[p]) ^ (multiplicity p (n+1) + 1) ∣ ((star a) ^ (n+1)).im ∧
      ((star a) ^ (n+1)).im ∣ (p : ℤ_[p]) ^ (multiplicity p (n+1) + 1)
    rw [← star_pow, im_star]
    simpa using hi (n+1) (Nat.succ_ne_zero n)

end Q473Plus.Surface


