import Q473Plus.Surface.BracketGenerate
import Q473Plus.Surface.Quadratic

namespace Q473Plus.Surface.Powerback658
open QuadraticAlgebra Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime]

theorem powerback (hp : 5 ≤ p) (L h : ℕ) (hL : 2 ≤ L)
    (D : ℤ_[p]) (x : QuadraticAlgebra ℤ_[p] D 0) (hx : x.norm = 1)
    (ha : IsUnit (x^(2^h)).re)
    (hd : (p : ℤ_[p])^(multiplicity p (2^h) + 1) ∣ (x^(2^h)).im)
    (he : (x^(2^h)).im ∣ (p : ℤ_[p])^(multiplicity p (2^h) + 1)) :
    (∃ u : ℤ_[p], IsUnit u ∧ (x^(2^h)).im = (p : ℤ_[p])*u) ∧
    surfaceF D ((p : ℤ_[p])^L) p (x^(2*2^h)).re (x^(2*2^h)).im ≤
      bracketSpan (matBracket ℤ_[p])
        (surfaceF D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im) := by
  have hn : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn' : ¬ p ∣ 2^h :=
    fun hdiv => hn ((Fact.out : p.Prime).dvd_of_dvd_pow hdiv)
  rw [multiplicity_eq_zero_of_not_dvd hn', zero_add, pow_one] at hd he
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hd he
  have hb : ∃ v : ℤ_[p], IsUnit v ∧ (x^(2^h)).im = (p : ℤ_[p])*v :=
    ⟨u, u.isUnit, hu.symm⟩
  refine ⟨hb, ?_⟩
  have h₂ : IsUnit (2 : ℤ_[p]) := by simpa using unit_number (p := p) 2 hn
  have ht : (p : ℤ_[p]) ∣ ((p : ℤ_[p])^L)^2 :=
    (dvd_pow_self _ (by omega : L ≠ 0)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have normN : (x^(2^h)).norm = 1 := by rw [map_pow, hx, one_pow]
  have hnrm : (x^(2^h)).re^2 - D*(x^(2^h)).im^2 = 1 := by
    simpa [norm_def, pow_two, mul_assoc] using normN
  have step : x^(2*2^h) = x^(2^h)*x^(2^h) := by rw [two_mul, pow_add]
  have reStep : (x^(2*2^h)).re = (x^(2^h)).re^2 + D*(x^(2^h)).im^2 := by
    rw [step, re_mul]
    ring
  have imStep : (x^(2*2^h)).im = 2*(x^(2^h)).re*(x^(2^h)).im := by
    rw [step, im_mul]
    ring
  rw [reStep, imStep]
  exact (surface_bracket_eq D ((p : ℤ_[p])^L) p _ _ h₂ ha hb ht hnrm).ge

end Q473Plus.Surface.Powerback658
