import Q473Plus.Effect.RelationDecision
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K F : Type} [Field K] [CommRing F] [IsReduced F] [Algebra K F] {n : ℕ}

theorem matrix_witness_reduced (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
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
    exact hp (IsReduced.eq_zero _ ⟨m,h⟩)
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
theorem matrixCheck_iff_reduced [DecidableEq K] (x : Fin n → F)
    (E : List (Formula K (Fin n))) (rel : relations x E) (p : Formula K (Fin n)) :
    (∃ c, matrixCheck E p c = true) ↔ chartExpression x p ≠ 0 := by
  constructor
  · rintro ⟨c,h⟩ hz
    simp only [matrixCheck,decide_eq_true_eq] at h
    apply matrix_sound E p (fun i => Matrix.of (c.2 i)) h.1 h.2.1 h.2.2
    rw [← rel,RingHom.mem_ker]
    exact (expression_aeval x p).trans hz
  · intro hp
    obtain ⟨d,y,hc,he,hn⟩ := matrix_witness_reduced x E rel p hp
    refine ⟨⟨d,fun i a b => y i a b⟩,?_⟩
    simp only [matrixCheck,decide_eq_true_eq]
    exact ⟨fun i j => (hc i j).eq,he,hn⟩

variable [Encodable K] [DecidableEq K]
def relationDecisionReduced (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (p : Formula K (Fin n)) : {b : Bool // b = true ↔ chartExpression x p = 0} := by
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun q => ⟨Encodable.encode q,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check : C → Bool := Sum.elim (zeroCheck E p) (matrixCheck E p)
  have yes : (∃ c, zeroCheck E p c = true) ↔ chartExpression x p = 0 := by
    rw [zeroCheck_spec,← rel,RingHom.mem_ker]
    change aeval x (p.poly id) = 0 ↔ _
    rw [expression_aeval]
  have no := matrixCheck_iff_reduced x E rel p
  have hit : ∃ c, check c = true := by
    classical
    by_cases h : chartExpression x p = 0
    · obtain ⟨c,hc⟩ := yes.mpr h
      exact ⟨.inl c,hc⟩
    · obtain ⟨c,hc⟩ := no.mpr h
      exact ⟨.inr c,hc⟩
  obtain ⟨c,hc⟩ := certificate decode onto check hit
  cases c with
  | inl c => exact ⟨true,iff_of_true rfl (yes.mp ⟨c,hc⟩)⟩
  | inr c => exact ⟨false,iff_of_false Bool.false_ne_true (no.mp ⟨c,hc⟩)⟩


def presentedEquality (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (p q : Formula K (Fin n)) : {b : Bool // b = true ↔ chartExpression x p = chartExpression x q} := by
  let z := relationDecisionReduced x E rel (.sub p q)
  refine ⟨z.val, z.property.trans ?_⟩
  exact sub_eq_zero

def presentedDecidable (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (p q : Formula K (Fin n)) : Decidable (chartExpression x p = chartExpression x q) :=
  decidable_of_iff ((presentedEquality x E rel p q).val = true)
    (presentedEquality x E rel p q).property

end Q473Plus.Effect.Payload
