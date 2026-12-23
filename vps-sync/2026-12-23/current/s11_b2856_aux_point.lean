import Mathlib

namespace Q473.Point2856
open MvPolynomial
noncomputable section

variable {k : Type} [Field k] {M : ℕ}
local notation "S" => Fin (M + 1)
variable (x : S → k)

def ray : MvPolynomial S k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.C (x i) * Polynomial.X)

lemma ray_X (i : S) : ray x (X i) = x i • (Polynomial.X : Polynomial k) := by
  simp [ray, Polynomial.smul_eq_C_mul]

lemma ray_form {p : MvPolynomial S k} {d : ℕ} (hp : p.IsHomogeneous d) :
    ray x p = Polynomial.C (aeval x p) * Polynomial.X ^ d := by
  change eval₂ Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) p =
    Polynomial.C (eval x p) * Polynomial.X ^ d
  rw [eval₂_eq_eval_map, map_eval, mul_comm _ (Polynomial.X ^ d)]
  have h := (hp.map (Polynomial.C : k →+* Polynomial k)).eval_smul
    Polynomial.X (Polynomial.C ∘ x)
  have he : (fun i => Polynomial.C (x i) * Polynomial.X) =
      (Polynomial.X : Polynomial k) • (Polynomial.C ∘ x) := by
    funext i
    exact mul_comm _ _
  rw [he]
  exact h

lemma ray_coeff (p : MvPolynomial S k) (d : ℕ) :
    (ray x p).coeff d = aeval x (homogeneousComponent d p) := by
  by_cases hd : p.totalDegree < d
  · have hz := homogeneousComponent_eq_zero d p hd
    rw [hz, map_zero]
    conv_lhs => rw [← sum_homogeneousComponent p, map_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : d ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    rw [ray_form x (homogeneousComponent_isHomogeneous i p),
      Polynomial.coeff_C_mul_X_pow, if_neg hne]
  · conv_lhs => rw [← sum_homogeneousComponent p, map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · rw [ray_form x (homogeneousComponent_isHomogeneous d p),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hi
      rw [ray_form x (homogeneousComponent_isHomogeneous i p),
        Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hi)]

def pointIdeal : Ideal (MvPolynomial S k) := RingHom.ker (ray x)

lemma mem_form {p : MvPolynomial S k} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ pointIdeal x ↔ aeval x p = 0 := by
  change ray x p = 0 ↔ _
  constructor
  · intro h
    simpa only [h, Polynomial.coeff_zero, homogeneousComponent_eq_self hp] using
      (ray_coeff x p d).symm
  · intro h
    rw [ray_form x hp, h, map_zero, zero_mul]

theorem point_properties (I : Ideal (MvPolynomial S k))
    (homogeneous : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (hx : x ≠ 0 ∧ ∀ p ∈ I, aeval x p = 0) :
    I ≤ pointIdeal x ∧ (pointIdeal x).IsPrime ∧
    (∀ p ∈ pointIdeal x, ∀ d, homogeneousComponent d p ∈ pointIdeal x) ∧
    ∃ b, X b ∉ pointIdeal x := by
  refine ⟨?_, RingHom.ker_isPrime (ray x), ?_, ?_⟩
  · intro p hp
    change ray x p = 0
    apply Polynomial.ext
    intro d
    rw [ray_coeff, hx.2 _ (homogeneous p hp d), Polynomial.coeff_zero]
  · intro p hp d
    change ray x p = 0 at hp
    rw [mem_form x (homogeneousComponent_isHomogeneous d p), ← ray_coeff, hp,
      Polynomial.coeff_zero]
  · by_contra! hall
    apply hx.1
    funext i
    have h : ray x (X i) = 0 := hall i
    simpa [ray] using h

end
end Q473.Point2856
