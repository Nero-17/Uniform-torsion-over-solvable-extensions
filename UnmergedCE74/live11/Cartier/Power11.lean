import Power09
import Mathlib

namespace Cartier473

variable {σ ι R : Type*} [CommRing R] [DecidableEq σ]

/-- On the standard projective chart the pivot coordinate becomes one.
The remaining coordinates are indexed by the complement of the pivot. -/
noncomputable def dehom11 (R : Type*) [CommRing R] (i : σ) :
    MvPolynomial σ R →+* MvPolynomial {j : σ // j ≠ i} R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if hj : j = i then 1 else MvPolynomial.X ⟨j, hj⟩)

theorem dehom11_pivot (i : σ) :
    dehom11 R i (MvPolynomial.X i) = 1 := by
  simp [dehom11]

theorem dehom11_other (i j : σ) (hj : j ≠ i) :
    dehom11 R i (MvPolynomial.X j) = MvPolynomial.X ⟨j, hj⟩ := by
  simp [dehom11, hj]

theorem power11_charts (g : ι → MvPolynomial σ R)
    (J : Ideal (MvPolynomial σ R)) (h : MvPolynomial σ R) (n : ℕ)
    (eqn : Ideal.span (Set.range g) ^ n ⊔ J = Ideal.span {h} ⊔ J)
    (i : σ) {T : Type*} [CommRing T]
    (q : MvPolynomial {j : σ // j ≠ i} R →+* T)
    (kill : Ideal.map (dehom11 R i) J ≤ RingHom.ker q) :
    Ideal.span (Set.range (fun j => q (dehom11 R i (g j)))) ^ n =
      Ideal.span {q (dehom11 R i h)} :=
  power09_restrict (dehom11 R i) q g J h n eqn kill

theorem power11_chart_base_change (g : ι → MvPolynomial σ R)
    (J : Ideal (MvPolynomial σ R)) (h : MvPolynomial σ R) (n : ℕ)
    (i : σ) {T : Type*} [CommRing T]
    (b : MvPolynomial {j : σ // j ≠ i} R →+* T)
    (eqn : Ideal.span (Set.range (fun j => dehom11 R i (g j))) ^ n ⊔
      Ideal.map (dehom11 R i) J =
      Ideal.span {dehom11 R i h} ⊔ Ideal.map (dehom11 R i) J) :
    Ideal.span (Set.range (fun j => b (dehom11 R i (g j)))) ^ n ⊔
      Ideal.map b (Ideal.map (dehom11 R i) J) =
      Ideal.span {b (dehom11 R i h)} ⊔ Ideal.map b (Ideal.map (dehom11 R i) J) := by
  have e := power09_base_change b _ _ _ n eqn
  rw [power09_sections] at e
  exact e

end Cartier473
