import Q473Plus.Effect.PatchRelations
import Q473Plus.Effect.AffineSeparation
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n d : ℕ}

def matrixExpression (y : Fin n → Matrix (Fin d) (Fin d) K) :
    Formula K (Fin n) → Matrix (Fin d) (Fin d) K
  | .coeff a => algebraMap K _ a
  | .var i => y i
  | .sub u v => matrixExpression y u - matrixExpression y v
  | .add u v => matrixExpression y u + matrixExpression y v
  | .mul u v => matrixExpression y u * matrixExpression y v

theorem matrixExpression_map (f : MvPolynomial (Fin n) K →ₐ[K] Matrix (Fin d) (Fin d) K)
    (p : Formula K (Fin n)) :
    matrixExpression (fun i => f (X i)) p = f (p.poly id) := by
  induction p <;> simp_all [matrixExpression,Formula.poly]

theorem matrix_witness (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (p : Formula K (Fin n)) (hp : chartExpression x p ≠ 0) :
    ∃ (d : ℕ) (y : Fin n → Matrix (Fin d) (Fin d) K),
      (∀ i j, Commute (y i) (y j)) ∧ (∀ u ∈ E, matrixExpression y u = 0) ∧
      matrixExpression y p ≠ 0 := by
  let I := RingHom.ker (aeval (R := K) x).toRingHom
  have hn : p.poly id ∉ I.jacobson := by
    rw [← Ideal.radical_eq_jacobson]
    rintro ⟨m,hm⟩
    have h : aeval x (p.poly id ^ m) = 0 := RingHom.mem_ker.mp hm
    rw [map_pow,expression_aeval] at h
    exact (pow_ne_zero m hp) h
  rw [Ideal.jacobson,Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨J,hJ,hpJ⟩ := hn
  have : J.IsMaximal := hJ.2
  let _ := Ideal.Quotient.field J
  have : Module.Finite K (MvPolynomial (Fin n) K ⧸ J) :=
    finite_of_finite_type_of_isJacobsonRing K _
  let b := Module.finBasis K (MvPolynomial (Fin n) K ⧸ J)
  let f := (Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ K J)
  have eq (u : Formula K (Fin n)) :
      matrixExpression (fun i => f (X i)) u = 0 ↔ u.poly id ∈ J := by
    rw [matrixExpression_map,AlgHom.comp_apply,map_eq_zero_iff _
      (Algebra.leftMulMatrix_injective b)]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨_,fun i => f (X i),fun i j => (Commute.all (X i) (X j)).map f,?_,mt (eq p).mp hpJ⟩
  intro u hu
  apply (eq u).mpr
  apply (show I ≤ J from hJ.1)
  rw [show I = _ from rel]
  exact Ideal.subset_span ⟨u,hu,rfl⟩
end Q473Plus.Effect.Payload

