import AtlasSectionCoords
import AtlasSectionTarget
import AtlasSectionGlueParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473Plus.Effect.FiniteProof
variable {K L T Ω : Type} [Field K] [Field L] [DecidableEq L] [Encodable L] [Field T] [Field Ω] [Algebra L Ω]
  [Algebra K L] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
  [Algebra L T] [IsAlgClosed T]
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
theorem negative_of_joint_numerator
    {b : ℕ} (H : Fin b → List (Formula L (Fin b))) (dim : ℕ)
    [IsIntegral (equationTarget H)]
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    {J : Type} (U : J → (equationTarget H).Opens) [∀ j, Nonempty (U j)]
    (idx : J → live (equationCoordinates H)) (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j)) (i : J) {l : ℕ}
    (d : Fin l ≃ live (equationCoordinates H)) (D : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint (equationTarget H) ∈ U i)

    (e : ℕ) (he : 0 < e) {n c : ℕ} (z : Fin c → L) (F : J → List (Formula K (Fin n ⊕ Fin c)))
    (left right fi fj : J → Fin n)
    (passed : ∀ j, Query.holds id (sectionGlueParam (F j) (left j)
      (right j) (fi j) (fj j)) (algebraMap L Ω ∘ z))
    (k : Fin b) (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (hit : Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z))
    (same : H k = E.map (specializeGraphParameter z)) :
            letI := baseField (equationBase H)
            let A := fun k => imageRing (equationBase H) (U k)
            let h := fun k => pivots (equationCoordinates H) (idx k)
            let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
            let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
            letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
            ∃ x : Fin b → imageRing (equationBase H) V,
                Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x (E.map (specializeGraphParameter z)) ∧
                (∀ (a : ∀ j, A j) (ι : (equationTarget H).functionField →ₐ[L] T),                   (∃ den : (equationTarget H).functionField,
                    (a i : (equationTarget H).functionField) * den =
                     ((chartExpression x (specializeGraphParameter z w) : imageRing (equationBase H) V) : (equationTarget H).functionField)) →
                (∀ j, ∃ y : Fin n → T, Query.holds id (vanishes ((F j).map (specializeGraphParameter z))) y ∧
                  y (left j) = ι (a j : (equationTarget H).functionField) ∧ y (right j) = ι (a i : (equationTarget H).functionField) ∧
                  y (fi j) = ι (chartFactor h t (-1,e) i) ∧ y (fj j) = ι (chartFactor h t (-1,e) j)) →
                NegativeSectionProof (equationBase H) dim) := by
  letI := baseField (equationBase H)
  let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
  letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
  letI := (baseRing (equationBase H) V).toAlgebra
  let u : Fin b → Γ(equationTarget H,V) := fun l => (equationCoordinates H).app _ (coordRatio l k)
  have hu : Algebra.adjoin L (Set.range u) = ⊤ :=
    all_chart_generates (equationBase H) (equationCoordinates H) (Equiv.refl _) k
  let x := fun j => imageEquiv (equationBase H) V (u j)
  have hrel : relations u (H k) := rels k
  obtain ⟨full,rel⟩ := section_equations_image (equationBase H) V (H k) u ⟨hu,hrel⟩
  rw [same] at rel
  refine ⟨x,full,rel,?_⟩
  rintro a ι ⟨den,eq⟩ hg
  obtain ⟨v,hv⟩ := sectionPointEval z E w x full rel hit
  have hn : (a i : (equationTarget H).functionField) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at eq
    apply hv
    have h0 : chartExpression x (specializeGraphParameter z w) = 0 := Subtype.ext eq.symm
    rw [h0,map_zero]

  let h := fun j => pivots (equationCoordinates H) (idx j)
  let frames := atlas_frame_normalize_of_iso U D f hp i h
  let t := Classical.choose frames
  have hm := sectionGlueQuery (fun j => imageRing (equationBase H) (U j)) h t (-1,e) ι i a
    (fun j => vanishes ((F j).map (specializeGraphParameter z))) left right fi fj
    (fun j => sectionGlueTransfer _ _ _ _ _ _ ((sectionGlueParam_spec _ _ _ _ _ z).mp (passed j))) hg
  exact negative_of_local_evaluation (Ω := (equationTarget H).functionField) (equationBase H)
    dim U (equationCoordinates H) idx t i d D can f cover hp (Classical.choose_spec frames)
    ι.toRingHom e he ⟨projective_tuple_regular _ U _ idx sub t d,a,
      (imageRing (equationBase H) (U i)).val,hn,hm⟩
#print axioms negative_of_joint_numerator
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


