import Q473Plus.Effect.RelationDecision
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

noncomputable def equationIdeal (E : List (Formula K (Fin n))) :=
  Ideal.span ((fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E})

theorem emptyCertificate [DecidableEq K] (E : List (Formula K (Fin n))) :
    (∃ c, zeroCheck E (.coeff 1) c = true) ↔ equationIdeal E = ⊤ := by
  rw [zeroCheck_spec,Ideal.eq_top_iff_one]
  simp only [Formula.poly,id_eq,map_one,equationIdeal]

theorem nonemptyCertificate [DecidableEq K] (E : List (Formula K (Fin n))) :
    (∃ c, matrixCheck E (.coeff 1) c = true) ↔ equationIdeal E ≠ ⊤ := by
  constructor
  · rintro ⟨c,h⟩ ht
    simp only [matrixCheck,decide_eq_true_eq] at h
    apply matrix_sound E (.coeff 1) (fun i => Matrix.of (c.2 i)) h.1 h.2.1 h.2.2
    change _ ∈ equationIdeal E
    rw [ht]
    trivial
  · intro ne
    obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ ne
    let _ := Ideal.Quotient.field J
    have : Module.Finite K (MvPolynomial (Fin n) K ⧸ J) :=
      finite_of_finite_type_of_isJacobsonRing K _
    let b := Module.finBasis K (MvPolynomial (Fin n) K ⧸ J)
    let f := (Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ K J)
    let y := fun i => f (X i)
    have eq (u : Formula K (Fin n)) : matrixExpression y u = 0 ↔ u.poly id ∈ J := by
      rw [show y = fun i => f (X i) from rfl,matrixExpression_map,AlgHom.comp_apply,
        map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b)]
      exact Ideal.Quotient.eq_zero_iff_mem
    have nz : matrixExpression y (.coeff 1) ≠ 0 := by
      intro h
      have a := (eq _).mp h
      simp only [Formula.poly,id_eq,map_one] at a
      exact hJ.ne_top (by rw [Ideal.eq_top_iff_one]; exact a)
    refine ⟨⟨_,fun i a b => y i a b⟩,?_⟩
    simp only [matrixCheck,decide_eq_true_eq]
    refine ⟨fun i j => ((Commute.all (X i) (X j)).map f).eq,fun u hu => ?_,nz⟩
    exact (eq u).mpr (le (Ideal.subset_span ⟨u,hu,rfl⟩))

def nonemptyTest [Encodable K] [DecidableEq K] (E : List (Formula K (Fin n))) :
    {b : Bool // b = true ↔ equationIdeal E ≠ ⊤} := by
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun q => ⟨Encodable.encode q,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check : C → Bool := Sum.elim (zeroCheck E (.coeff 1)) (matrixCheck E (.coeff 1))
  have hit : ∃ c, check c = true := by
    classical
    by_cases h : equationIdeal E = ⊤
    · obtain ⟨c,hc⟩ := (emptyCertificate E).mpr h
      exact ⟨.inl c,hc⟩
    · obtain ⟨c,hc⟩ := (nonemptyCertificate E).mpr h
      exact ⟨.inr c,hc⟩
  obtain ⟨c,hc⟩ := certificate decode onto check hit
  cases c with
  | inl c => exact ⟨false,iff_of_false Bool.false_ne_true (not_not.mpr ((emptyCertificate E).mp ⟨c,hc⟩))⟩
  | inr c => exact ⟨true,iff_of_true rfl ((nonemptyCertificate E).mp ⟨c,hc⟩)⟩

end Q473Plus.Effect.Payload
