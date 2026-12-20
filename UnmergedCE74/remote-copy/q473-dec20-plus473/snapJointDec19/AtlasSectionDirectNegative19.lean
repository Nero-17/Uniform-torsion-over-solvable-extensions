import AtlasSectionFourDifferentials19
import AtlasSectionGeneric19
import AtlasSectionGate19
import CommonDominantSection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4200
theorem negative_direct19 {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    [IsAlgClosed Ω] [DecidableEq L] [Encodable L] {b c r : ℕ}
    (y : Fin c → L) (S : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (H : Fin b → List (Formula L (Fin b))) (same : ∀ i, H i = (S i).map (specializeGraphParameter y))
    [IsIntegral (equationTarget H)] [IsProper (equationBase H)]
    [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (patches : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (a : Fin b) (dim : ℕ)
    (C : SectionChartData H y a (.coeff 1) (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) :
    NegativeSectionProof (equationBase H) dim := by
  classical
  letI := C.ne
  letI := baseField (equationBase H)
  let d := (Fintype.equivFin (live (equationCoordinates H))).symm
  have patch : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _)
      (fun i => (S i).map (specializeGraphParameter y)) := by
    rw [← funext same]; exact patches
  have hit := (live_query_iff19 (Ω := Ω) (equationBase H) (equationCoordinates H)
    y S patch a).mpr ⟨⟨_, C.ui (C.hp C.i)⟩⟩
  have passed : Query.holds id (sectionGlueParam (sectionFour19 K c) 0 1 2 3)
      (algebraMap L Ω ∘ y) := by
    rw [sectionGlueParam_spec,sectionGlueSingle_spec]
    exact fun z hz => (sectionFour19_iff y z).mp hz
  obtain ⟨x,full,rel,finish⟩ := negative_of_joint_numerator
    (T := AlgebraicClosure (equationTarget H).functionField) (Ω := Ω)
    H dim patches C.U C.idx C.sub C.i d C.D C.can C.f C.cover C.hp C.e C.he y
    (fun _ => sectionFour19 K c) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)
    (fun _ => passed) a C.ui (S a) (.coeff 1) hit (same a)
  rw [← same a] at rel
  obtain ⟨v,den,ha,ι,generic⟩ := C.toClosure19.genericData x full rel
  exact finish v ι ⟨den,ha⟩ generic
#print axioms negative_direct19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
