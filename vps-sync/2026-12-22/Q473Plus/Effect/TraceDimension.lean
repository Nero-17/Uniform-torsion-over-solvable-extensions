import Q473Plus.Effect.SearchDimension
import Q473Plus.Effect.ErasedJacobian
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {n : ℕ}

def traceDimension (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)
    (dim : ℕ) : Bool :=
  let A := erasedJacobian E ok
  erasedTest E ok (.sub (matrixSum 1 fun i => A i i) (.coeff dim))

variable [CharZero K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] [Algebra.Smooth K R]

theorem traceDimension_correct (F : Type) [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)
    (ok : ValidJacobianInput E) (dim : ℕ) :
    traceDimension E ok dim = true ↔ Algebra.trdeg K F = dim := by
  classical
  have sum {r : ℕ} (t : Fin r → Formula K (Fin n)) :
      chartExpression x (matrixSum 1 t) = ∑ i, chartExpression x (t i) := by
    induction r with
    | zero => simp [matrixSum,chartExpression]
    | succ r ih => rw [matrixSum,chartExpression,ih,Fin.sum_univ_succ]; rfl
  have ev : (erasedJacobian E ok).map (chartExpression x) = (jacobianSearch x full E rel).val := by
    rw [erasedJacobian_eq x full E rel ok]
    exact (jacobianCode x full E rel (domainTest x E rel).val (domainTest x E rel).property).property
  let m := searchDimension (F := F) x full E rel
  have ht : Algebra.trdeg K F = m.val := m.property.2
  obtain ⟨t,sec,coeff⟩ := (jacobianSearch x full E rel).property.2
  have tr := differential_trace _ _ t sec coeff ht
  rw [← ev] at tr
  unfold traceDimension
  dsimp only
  rw [erasedTest_correct E ok,← rel,RingHom.mem_ker]
  change MvPolynomial.aeval x _ = 0 ↔ _
  rw [expression_aeval,chartExpression,chartExpression,sum,map_natCast,sub_eq_zero,ht]
  simp only [Matrix.map_apply] at tr
  rw [tr]
  constructor
  · intro h
    have eq : m.val = dim := by
      apply Nat.cast_injective (R := K)
      apply (algebraMap K R).injective
      simpa using h
    rw [eq]
  · intro h
    have eq : m.val = dim := Nat.cast_injective h
    rw [eq]
end Q473Plus.Effect.Payload
