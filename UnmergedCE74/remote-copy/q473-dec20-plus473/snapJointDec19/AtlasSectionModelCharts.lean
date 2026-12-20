import AtlasSectionClosureData
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
set_option maxHeartbeats 4000000
theorem section_model_of_charts {b c p q n r : ℕ}
    (z : Fin c → ℂ) (u : Fin p → ℂ) (w : Fin q → ℂ)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (k : Fin b)
    (N : Formula K (Fin b ⊕ Fin (c+(p+q))))
    (F : Fin r → List (Formula K (Fin n ⊕ Fin (c+(p+q)))))
    (l s i j : Fin r → Fin n)
    (extra : Query K (Fin (c+(p+q))))
    (ok : Query.holds id extra (Fin.append z (Fin.append u w)))
    (hn : Query.holds id (sectionPointQuery
      ((T k).map (fun a => a.relabel (Sum.map id (Fin.castAdd (p+q))))) N)
      (Fin.append z (Fin.append u w)))
    (hg : ∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a))
      (Fin.append z (Fin.append u w)))
    (charts : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin (c+(p+q)) → L),
      let H := fun a => (T a).map (specializeGraphParameter (y ∘ Fin.castAdd (p+q)))
      Query.holds id extra (fun a => (y a : AlgebraicClosure K)) →
      ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
        [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
        Nonempty (SectionClosureData H y k N F l s i j)) :
    ∃ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ) (model : Query K (Fin d)),
      v ∘ f = z ∧ Query.holds id model v ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
        Query.holds id model (fun a => (y a : AlgebraicClosure K)) →
        let H := fun a => (T a).map (specializeGraphParameter (y ∘ f))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
            NegativeSectionProof (equationBase H) dim := by
  classical
  refine section_model z u w T k N F l s i j extra ok hn hg ?_
  intro L nf fin dec enc y H hx hit passed dim pos eq integ sm prop closed rels
  obtain ⟨C⟩ := charts L y hx rels
  letI := C.ne
  letI := baseField (equationBase H)
  let d := (Fintype.equivFin (live (equationCoordinates H))).symm
  have same : H k = ((T k).map (fun a => a.relabel (Sum.map id (Fin.castAdd (p+q))))).map
      (specializeGraphParameter y) := (specializeGraphParameter_relabel_list _ y (T k)).symm
  obtain ⟨x,full,rel,finish⟩ := negative_of_joint_numerator
    (T := AlgebraicClosure (equationTarget H).functionField) (Ω := AlgebraicClosure K)
    H dim rels C.U C.idx C.sub C.i d C.D C.can C.f C.cover C.hp C.e C.he y F l s i j
    passed k C.ui _ N hit same
  rw [← same] at rel
  obtain ⟨a,den,ha,ι,generic⟩ := C.genericData x full rel
  exact finish a ι ⟨den,ha⟩ generic
#print axioms section_model_of_charts
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
