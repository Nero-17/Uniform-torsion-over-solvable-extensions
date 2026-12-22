import Q473Plus.Effect.VectorSeparable

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes Polynomial
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k]
    {e : ℕ}

set_option maxHeartbeats 1200000 in
theorem fibre_projections (a : Fin e → k) (E : Set (MvPolynomial J k))
    (gt : ∀ y : algebraPoints E K, GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin e → K)
    (ho : MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z) (separableOpen k J e) ≠ 0)
    (eq : ∀ F ∈ E, ∀ i : Fin e, MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z)
      ((universalResidue e F).coeff i.val) = 0) :
    ∃ G : Fin e → IntermediateField k (IntermediateField.adjoin k (Set.range z)),
      (∀ i, GeneralType k (G i)) ∧ iSup G = ⊤ := by
  have hm := monicOfVector_monic a
  have hd := monicOfVector_degree a
  obtain ⟨p,hp⟩ := equation_coordinates _ hm hd E z (by
    simp only [monicOfVector_coeff]
    exact eq)
  obtain ⟨r,hr,hf⟩ := split_roots _ hm (monicOfVector_separable a z ho) hd
  let y := rootValues _ E r hf p
  let W := IntermediateField.adjoin k (Set.range z)
  have hw : W = IntermediateField.adjoin k
      (Set.range fun b : Fin e × J => (y b.1).val b.2) := by
    unfold W
    rw [← hp]
    apply interpolation_adjoin r hr p.val
    intro j
    exact lt_of_lt_of_eq (p.property.1 j)
      ((degree_eq_natDegree hm.ne_zero).trans (congrArg (fun u : ℕ => (u : WithBot ℕ)) hd))
  let v := fun i => (y i).val
  let G := fun i => IntermediateField.adjoin k (Set.range (projectionCoordinates v W hw i))
  refine ⟨G, ?_, projectionFields_top v W hw⟩
  intro i
  let iso := ((G i).equivMap W.val).trans
    (IntermediateField.equivOfEq (projectionFields_map v W hw i))
  exact Atlas.general_type_equiv iso.symm (gt (y i))

end Q473Plus.Effect.Degree

