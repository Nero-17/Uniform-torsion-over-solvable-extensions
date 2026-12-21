import Q473Plus.Volume.MarkedCoefficient

open AlgebraicGeometry Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical

/-- A unit times the e-th power of a local parameter has exact order e. -/
theorem marked_pullback_exact_order {R : Type*} [CommRing R] [IsDomain R]
    {z a u : R} {e : ℕ} (hz : z ≠ 0) (hn : ¬ IsUnit z)
    (hu : IsUnit u) (eqn : a = z ^ e * u) :
    z ^ e ∣ a ∧ ¬ z ^ (e + 1) ∣ a := by
  refine ⟨⟨u, eqn⟩, ?_⟩
  rintro ⟨b, hb⟩
  rw [eqn, pow_succ, mul_assoc] at hb
  have h : u = z * b := mul_left_cancel₀ (pow_ne_zero e hz) hb
  exact hn (isUnit_of_dvd_unit ⟨b, h⟩ hu)

/-- Keep the full scheme-theoretic multiplicity after pulling back a marked section. -/
theorem marked_pullback_coefficient_order
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) c) =
      algebraMap ℂ Z.functionField c)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))
    (j : J) (i : ι) {R : Type*} [CommRing R] [IsDomain R] (φ : Γ(Z, W j) →+* R)
    (z u : R) (e : ℕ) (hz : z ≠ 0) (hn : ¬ IsUnit z) (hu : IsUnit u)
    (eqn : φ (equations i j) = z ^ e * u)
    (t : ↥(markedCoefficientSpace Z W hZ w m equations)) (r : Γ(Z, W j))
    (hr : genericSection Z W w j (hZ j) r = t.val) :
    (z ^ e ∣ φ (equations i j) ∧ ¬ z ^ (e + 1) ∣ φ (equations i j)) ∧
      z ^ (e * m) ∣ φ r := by
  have order := marked_pullback_exact_order hz hn hu eqn
  refine ⟨order, ?_⟩
  rw [pow_mul]
  refine dvd_trans (pow_dvd_pow_of_dvd order.1 m) ?_
  rw [← map_pow]
  exact map_dvd φ (marked_coefficient_dvd Z W hZ w m equations t j r hr i)

end Q473Plus.Cad
