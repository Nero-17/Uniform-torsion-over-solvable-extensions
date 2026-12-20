import TowerVol24Geometric

namespace Q473Plus.Cad

/-- The one-component Hilbert expansion for the finite pushforward uses
Stacks 0BEN. With smaller support use 0BEM and zero generic length.
Using degree rather than natDegree includes zero-dimensional boundaries. -/
theorem tower_vol24_lead {C : Type} (s : Finset C) (e deg : C → ℕ)
    (r : ℕ) (p q : Polynomial ℝ) (length : ℕ) (weight : ℝ)
    (lower : (p - Polynomial.C (length : ℝ) * q).degree < (r : WithBot ℕ))
    (mass : length = ∑ x ∈ s, e x * deg x)
    (normal : ((r+1).factorial : ℝ) * q.coeff r = weight) :
    ((r+1).factorial : ℝ) * p.coeff r =
      weight * ((∑ x ∈ s, e x * deg x : ℕ) : ℝ) := by
  have h := Polynomial.coeff_eq_zero_of_degree_lt lower
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at h
  rw [h, ← mass, ← normal]
  ring

#print axioms tower_vol24_lead
end Q473Plus.Cad
