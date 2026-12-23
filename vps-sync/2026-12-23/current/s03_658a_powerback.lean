import Q473Plus.Surface.Squares

namespace Q473Plus.Surface
open QuadraticAlgebra Q473Plus.Exact Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem powerback658a (x : QuadraticAlgebra ℤ_[p] D 0)
    (hx : (p : QuadraticAlgebra ℤ_[p] D 0) ∣ x - 1)
    (L : ℕ) (hL : 2 ≤ L) (N : ℕ) :
    (p : ℤ_[p]) ∣ (x^N).im ∧
    bracketSpan (matBracket ℤ_[p])
      (surfaceF D ((p : ℤ_[p])^L) p (x^N).re (x^N).im) ≤
      surfaceF D ((p : ℤ_[p])^L) p (x^(2*N)).re (x^(2*N)).im := by
  obtain ⟨z, hz⟩ := (show (p : QuadraticAlgebra ℤ_[p] D 0) ∣ x^N - 1 by
    simpa using hx.trans (sub_dvd_pow_sub_pow x 1 N))
  have hb : (p : ℤ_[p]) ∣ (x^N).im := by
    refine ⟨z.im, ?_⟩
    simpa [im_sub, im_one, im_mul, re_natCast, im_natCast] using
      congrArg QuadraticAlgebra.im hz
  have ht : (p : ℤ_[p]) ∣ ((p : ℤ_[p])^L)^2 := by
    rw [← pow_mul]
    exact dvd_pow_self _ (by omega)
  have step : x^(2*N) = x^N * x^N := by rw [two_mul, pow_add]
  have hr : (x^(2*N)).re = (x^N).re^2 + D * (x^N).im^2 := by
    rw [step, re_mul]
    ring
  have hi : (x^(2*N)).im = 2 * (x^N).re * (x^N).im := by
    rw [step, im_mul]
    ring
  refine ⟨hb, ?_⟩
  rw [hr, hi]
  exact surface_bracket_le D _ _ _ _ hb ht

theorem dyadic_powerback658a (x u : QuadraticAlgebra ℤ_[p] D 0)
    (hx : x - 1 = (p : QuadraticAlgebra ℤ_[p] D 0) * u) (L h : ℕ) (hL : 2 ≤ L) :
    let N : ℕ := 2^h
    let F := fun j : ℕ => surfaceF D ((p : ℤ_[p])^L) p (x^j).re (x^j).im
    (p : ℤ_[p]) ∣ (x^N).im ∧ bracketSpan (matBracket ℤ_[p]) (F N) ≤ F (2*N) :=
  powerback658a x ⟨u, hx⟩ L hL (2^h)

#print axioms dyadic_powerback658a
end Q473Plus.Surface
