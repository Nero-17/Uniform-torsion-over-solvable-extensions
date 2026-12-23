import s08_2225_descendline

namespace Q473.CE74.Descend2225
open Matrix

theorem matrix_cyclic_descent {K : Type*} [Field K]
    {I J N : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype N]
    (A : I → Matrix N N K) (B : I → Matrix J J K)
    (P : Matrix N J K) (Q : Matrix J N K)
    (inter : ∀ i, A i * P = P * B i) (left : Q * P = 1)
    (u : J → AlgebraicClosure K) (μ : I → AlgebraicClosure K) (hu : u ≠ 0)
    (eig : ∀ i j, (∑ k, algebraMap K (AlgebraicClosure K) (B i j k) * u k) =
      μ i * u j) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (v : J → E) (ν : I → E) (w : N → E), v ≠ 0 ∧
        (∀ j, (v j : AlgebraicClosure K) = u j) ∧
        (∀ i, (ν i : AlgebraicClosure K) = μ i) ∧
        w = (P.map (algebraMap K E)).mulVec v ∧ w ≠ 0 ∧
        (∀ n, (w n : AlgebraicClosure K) =
          (P.map (algebraMap K (AlgebraicClosure K))).mulVec u n) ∧
        (∀ i, ((A i).map (algebraMap K E)).mulVec w = ν i • w) ∧
        ∀ c : I → E, (∑ i, c i • (A i).map (algebraMap K E)).mulVec w =
          (∑ i, c i * ν i) • w := by
  obtain ⟨E, fd, v, ν, hv, liftv, liftν, ev⟩ := descend_common_line B u μ hu eig
  let f := algebraMap K E
  let w := (P.map f).mulVec v
  have recover : (Q.map f).mulVec w = v := by
    unfold w
    rw [mulVec_mulVec, ← Matrix.map_mul, left, Matrix.map_one, one_mulVec] <;> simp
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    rw [← recover, hz, mulVec_zero]
  have ambient (i : I) : ((A i).map f).mulVec w = ν i • w := by
    have small : ((B i).map f).mulVec v = ν i • v := by
      funext j
      exact ev i j
    unfold w
    rw [mulVec_mulVec, ← Matrix.map_mul, inter i, Matrix.map_mul,
      ← mulVec_mulVec, small, mulVec_smul]
  refine ⟨E, fd, v, ν, w, hv, liftv, liftν, rfl, hw, ?_, ambient, ?_⟩
  · intro n
    change ((∑ j, f (P n j) * v j : E) : AlgebraicClosure K) =
      ∑ j, algebraMap K (AlgebraicClosure K) (P n j) * u j
    rw [IntermediateField.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← liftv j]
    rfl
  · intro c
    change (∑ i, c i • (A i).map f).mulVec w = _
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_mulVec, ambient, smul_smul]

#print axioms matrix_cyclic_descent
end Q473.CE74.Descend2225
