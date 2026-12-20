import AtlasSectionGeneric19
import AtlasSourceCommonRationalHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionRealize19 [Algebra K ℂ] {c b n r : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (l₀ l₁ : Fin b → Fin c) (k a : Fin b) (extra : Query K (Fin c))
    (N : Formula K (Fin b ⊕ Fin c)) (F : Fin r → List (Formula K (Fin n ⊕ Fin c)))
    (l s i o : Fin r → Fin n)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      let H := fun k => (T k).map (specializeGraphParameter y)
      Query.holds id extra (fun u => (y u : AlgebraicClosure K)) →
      ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
        [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
        Nonempty (SectionChartData H y a N F l s i o)) :
    ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both (.both (markedPair (T j) l₀ l₁ k) (.both extra
        (.both (sectionPointQuery (T a) N) (overlapConj 1
        (fun u => sectionGlueParam (F u) (l u) (s u) (i u) (o u))))))
        (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun u => (y u : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      emptyLogReference (equationBase H) ∧
        ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
          ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim := by
  classical
  intro L nf fin dec enc y check H
  obtain ⟨p,q,ne⟩ := (markedPair_spec (Ω := AlgebraicClosure K) (T j) l₀ l₁ k y).mp check.1.1
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.2.1).mp check.2.2
  obtain ⟨dim,pos,eq⟩ := markedPair_dimension (fieldDecision decideAtlas α field hf) ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass j hj (y ∘ l₀) (y ∘ l₁) p q k ne
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  refine ⟨empty _,dim,pos,eq,?_⟩
  intro integ
  obtain ⟨C⟩ := charts L y check.1.2.1 patches
  letI := C.ne
  letI := baseField (equationBase H)
  let d := (Fintype.equivFin (live (equationCoordinates H))).symm
  have passed := (overlapConj_base (fun u => sectionGlueParam (F u) (l u) (s u) (i u) (o u))
    (fun u => (y u : AlgebraicClosure K))).mp check.1.2.2.2
  obtain ⟨x,full,rel,finish⟩ := negative_of_joint_numerator
    (T := AlgebraicClosure (equationTarget H).functionField) (Ω := AlgebraicClosure K)
    H dim patches C.U C.idx C.sub C.i d C.D C.can C.f C.cover C.hp C.e C.he y F l s i o
    passed a C.ui (T a) N check.1.2.2.1 rfl
  obtain ⟨v,den,ha,ι,generic⟩ := C.toClosure19.genericData x full rel
  exact finish v ι ⟨den,ha⟩ generic
#print axioms sectionRealize19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

