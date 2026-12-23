import s07_1939_gram_reduce
import s07_1939_swap_clear

namespace Q473.CE74.SwapNumerator

open Matrix SwapClear
open scoped Kronecker
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n : ℕ} (E : I → Matrix J J ℤ) (e : J × J ≃ Fin n)

def G : Matrix I I ℤ := Matrix.of fun i j => (E i * E j).trace

def T : Mat n ℤ :=
  (∑ i, ∑ j, (G E).adjugate j i • (E i ⊗ₖ E j)).submatrix e.symm e.symm

variable (K : Type*) [Field K]

def rep (i : I) := (Int.castRingHom K).mapMatrix (E i)

def dual (i : I) : Matrix J J K :=
  ∑ j, (((G E).adjugate j i : K) / ((G E).det : K)) • rep E K j

def S : Mat n K :=
  (∑ i, rep E K i ⊗ₖ dual E K i).submatrix e.symm e.symm

lemma trace_rep (i k : I) :
    (rep E K i * rep E K k).trace = ((G E i k : ℤ) : K) := by
  unfold rep
  rw [← map_mul]
  exact (AddMonoidHom.map_trace (Int.castRingHom K) (E i * E k)).symm

lemma trace_dual (hd : ((G E).det : K) ≠ 0) (i j : I) :
    (rep E K i * dual E K j).trace = if i = j then 1 else 0 := by
  have ha := congrArg (fun M : Matrix I I ℤ => M i j) (Matrix.mul_adjugate (G E))
  change ((G E) * (G E).adjugate) i j = ((G E).det • (1 : Matrix I I ℤ)) i j at ha
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at ha
  have hb : (∑ k, ((G E i k : ℤ) : K) * ((G E).adjugate k j : K)) =
      ((G E).det : K) * (if i = j then 1 else 0) := by
    have hh := congrArg (fun z : ℤ => (z : K)) ha
    by_cases hij : i = j <;> simpa [hij] using hh
  unfold dual
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_rep]
  calc
    _ = (∑ k, ((G E i k : ℤ) : K) * ((G E).adjugate k j : K)) / ((G E).det : K) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hb]; split <;> simp [hd]

lemma tensor_eq :
    S E e K = ((G E).det : K)⁻¹ • (Int.castRingHom K).mapMatrix (T E e) := by
  ext x y
  simp only [S, T, dual, rep, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Int.coe_castRingHom, div_eq_mul_inv]
  ring

theorem reduce_actual (D ℓ g : ℕ) (L : Type*) [Field L] [CharP L ℓ]
    (hpos : 0 < (G E).det.natAbs) (hbound : (G E).det.natAbs ≤ D) (hlt : D < ℓ)
    (hq : SwapClear.F (S E e ℚ) g = 0) :
    (∀ i j, (rep E ℚ i * dual E ℚ j).trace = if i = j then 1 else 0) ∧
    (∀ i j, (rep E L i * dual E L j).trace = if i = j then 1 else 0) ∧
    S E e ℚ = ((G E).det : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (T E e) ∧
    S E e L = ((G E).det : L)⁻¹ • (Int.castRingHom L).mapMatrix (T E e) ∧
    SwapClear.F (S E e L) g = 0 := by
  have hd : (G E).det ≠ 0 := by
    intro h
    simp [h] at hpos
  have hdL := (gram_reduce_1939 (G E) D ℓ L hpos hbound hlt).1
  rw [← RingHom.map_det] at hdL
  have hdQ : ((G E).det : ℚ) ≠ 0 := by exact_mod_cast hd
  refine ⟨trace_dual E ℚ hdQ, trace_dual E L hdL, tensor_eq E e ℚ, tensor_eq E e L, ?_⟩
  rw [tensor_eq] at hq ⊢
  exact (s07_1939_swap_clear (L := L) (T E e) (G E).det hd hdL g hq).2

end
end Q473.CE74.SwapNumerator
