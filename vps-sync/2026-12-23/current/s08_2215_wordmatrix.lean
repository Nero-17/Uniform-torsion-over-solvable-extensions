import s08_2215_reppoly
import s08_2215_wordpoly

namespace Q473.CE74.Word2215
open MvPolynomial
noncomputable section

variable {r m : ℕ} {R : Type*} [CommRing R] (a : Vars r m → R)

def wordMatrix : (n : ℕ) → Word r n → Matrix (Fin m) (Fin m) R
  | 0, w => RepPoly.mat a (show Fin r from w)
  | n+1, w =>
    let p : Word r n × Word r n := w
    wordMatrix n p.1 * wordMatrix n p.2 - wordMatrix n p.2 * wordMatrix n p.1

variable (h : ∀ (i j : Fin r) (s t : Fin m), aeval a (RepPoly.relation i j s t) = 0)
include h

theorem bracket_sum (x y : Fin r → R) :
    (∑ k : Fin r, (∑ i : Fin r, ∑ j : Fin r, x i * y j * a (.inl (i,j,k))) •
      RepPoly.mat a k) =
    (∑ i, x i • RepPoly.mat a i) * (∑ j, y j • RepPoly.mat a j) -
    (∑ j, y j • RepPoly.mat a j) * (∑ i, x i • RepPoly.mat a i) := by
  have rel := (RepPoly.vanish_iff a).mp h
  simp only [Finset.sum_smul]
  conv_rhs =>
    lhs
    rw [Finset.sum_mul]
  conv_rhs =>
    rhs
    rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  conv_rhs =>
    rhs
    rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = (x i * y j) • (∑ k : Fin r, a (.inl (i,j,k)) • RepPoly.mat a k) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = _ := by
      rw [← rel i j, smul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (y j) (x i)]

theorem word_matrix (n : ℕ) (w : Word r n) :
    (∑ i, coord a n w i • RepPoly.mat a i) = wordMatrix a n w := by
  induction n with
  | zero =>
    change Fin r at w
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
    · simp [coord, wordMatrix]
    · intro i _ hi
      simp [coord, Ne.symm hi]
  | succ n ih =>
    let p : Word r n × Word r n := w
    have eq := bracket_sum a h (coord a n p.1) (coord a n p.2)
    rw [ih p.1, ih p.2] at eq
    simpa only [coord, wordMatrix, p] using eq

theorem word_action (n : ℕ) (w : Word r n) (s : Fin m) :
    eval₂Hom (Int.castRingHom R) a (actionPoly n w s) =
      Matrix.mulVec (wordMatrix a n w) (fun t => a (.inr (.inr t))) s := by
  rw [specialize_action, ← word_matrix a h n w]
  simp only [action, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, RepPoly.mat, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end
end Q473.CE74.Word2215
