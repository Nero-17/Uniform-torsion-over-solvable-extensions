import Mathlib

namespace Q473.Point2856Rebuild

open MvPolynomial
noncomputable section

variable {k : Type*} [Field k] {M : ℕ} (x : Fin (M+1) → k)

def ray : MvPolynomial (Fin (M+1)) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval (fun i : Fin (M+1) => Polynomial.C (x i) * Polynomial.X)

def pointIdeal : Ideal (MvPolynomial (Fin (M+1)) k) := RingHom.ker (ray x)

theorem ray_X (i : Fin (M+1)) :
    ray x (MvPolynomial.X i) = x i • Polynomial.X := by
  rw [Polynomial.smul_eq_C_mul]
  simp [ray]

theorem ray_form {p : MvPolynomial (Fin (M+1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    ray x p = Polynomial.C (MvPolynomial.aeval x p) * Polynomial.X ^ d := by
  change MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
    (fun i : Fin (M+1) => Polynomial.C (x i) * Polynomial.X) p =
    Polynomial.C (MvPolynomial.eval₂ (RingHom.id k) x p) * Polynomial.X ^ d
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s hs
  simp only [RingHom.id_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, hp.degree_eq_sum_deg_support hs, mul_assoc]

theorem ray_coeff (p : MvPolynomial (Fin (M+1)) k) (d : ℕ) :
    (ray x p).coeff d = MvPolynomial.aeval x (homogeneousComponent d p) := by
  have expand : ray x p = ∑ j ∈ Finset.range (p.totalDegree + 1),
      ray x (homogeneousComponent j p) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [expand, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
  · rw [ray_form x (homogeneousComponent_isHomogeneous _ _),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [ray_form x (homogeneousComponent_isHomogeneous _ _),
      Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
  · intro hd
    have lt : p.totalDegree < d := by
      rw [Finset.mem_range] at hd
      omega
    rw [homogeneousComponent_eq_zero d p lt, map_zero, Polynomial.coeff_zero]

theorem mem_form {p : MvPolynomial (Fin (M+1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    p ∈ pointIdeal x ↔ MvPolynomial.aeval x p = 0 := by
  change ray x p = 0 ↔ _
  rw [ray_form x hp]
  rw [mul_eq_zero, Polynomial.C_eq_zero, or_iff_left (pow_ne_zero d (Polynomial.X_ne_zero : (Polynomial.X : Polynomial k) ≠ 0))]

theorem point_properties (I : Ideal (MvPolynomial (Fin (M+1)) k))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I)
    (hx : x ≠ 0 ∧ ∀ p ∈ I, MvPolynomial.aeval x p = 0) :
    I ≤ pointIdeal x ∧ (pointIdeal x).IsPrime ∧
    (∀ p ∈ pointIdeal x, ∀ d : ℕ, homogeneousComponent d p ∈ pointIdeal x) ∧
    ∃ b : Fin (M+1), MvPolynomial.X b ∉ pointIdeal x := by
  refine ⟨?_, RingHom.ker_isPrime (ray x), ?_, ?_⟩
  · intro p hp
    change ray x p = 0
    apply Polynomial.ext
    intro d
    rw [ray_coeff, hx.2 _ (hI p hp d), Polynomial.coeff_zero]
  · intro p hp d
    change ray x p = 0 at hp
    apply (mem_form x (homogeneousComponent_isHomogeneous _ _)).mpr
    rw [← ray_coeff, hp, Polynomial.coeff_zero]
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hx.1
    refine ⟨b, fun bad => hb ?_⟩
    change ray x (MvPolynomial.X b) = 0 at bad
    rw [ray_X, Polynomial.smul_eq_C_mul] at bad
    exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right Polynomial.X_ne_zero)

end
end Q473.Point2856Rebuild

#print axioms Q473.Point2856Rebuild.ray
#print axioms Q473.Point2856Rebuild.pointIdeal
#print axioms Q473.Point2856Rebuild.ray_X
#print axioms Q473.Point2856Rebuild.ray_form
#print axioms Q473.Point2856Rebuild.ray_coeff
#print axioms Q473.Point2856Rebuild.mem_form
#print axioms Q473.Point2856Rebuild.point_properties
