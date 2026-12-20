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
theorem negative_of_parametric_charts
    {b : ℕ} (H : Fin b → List (Formula L (Fin b))) (dim : ℕ)
    [IsIntegral (equationTarget H)]
    (solve : Query L Empty → Bool) (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ticket : ℕ) (pass : equationAtlasCheck solve H ticket = true)
    {J : Type} (U : J → (equationTarget H).Opens) [∀ j, Nonempty (U j)]
    (idx : J → live (equationCoordinates H)) (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j)) (i : J) {l : ℕ}
    (d : Fin l ≃ live (equationCoordinates H)) (D : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint (equationTarget H) ∈ U i)

    (e : ℕ) (he : 0 < e) {n c : ℕ} (z : Fin c → L) (F : J → List (Formula K (Fin n ⊕ Fin c)))
    (left right fi fj : J → Fin n)
    (passed : ∀ j, Query.holds id (sectionGlueParam (F j) (left j)
      (right j) (fi j) (fj j)) (algebraMap L Ω ∘ z))
    (k : Fin b) (ui : U i = (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (hit : Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z))
    (same : H k = E.map (specializeGraphParameter z)) :
            letI := baseField (equationBase H)
            let A := fun k => imageRing (equationBase H) (U k)
            let h := fun k => pivots (equationCoordinates H) (idx k)
            let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
            ∃ x : Fin b → A i,
                Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x (E.map (specializeGraphParameter z)) ∧
                (∀ (a : ∀ j, A j) (ι : (equationTarget H).functionField →ₐ[L] T), a i = chartExpression x (specializeGraphParameter z w) →
                (∀ j, ∃ y : Fin n → T, Query.holds id (vanishes ((F j).map (specializeGraphParameter z))) y ∧
                  y (left j) = ι (a j : (equationTarget H).functionField) ∧ y (right j) = ι (a i : (equationTarget H).functionField) ∧
                  y (fi j) = ι (chartFactor h t (-1,e) i) ∧ y (fj j) = ι (chartFactor h t (-1,e) j)) →
                NegativeSectionProof (equationBase H) dim) := by
  letI := baseField (equationBase H)
  obtain ⟨x,full,rel⟩ := equation_section_coordinates H solve ref correct ticket pass (U i) k ui
  rw [same] at rel
  refine ⟨x,full,rel,?_⟩
  intro a ι eq hg
  exact negative_of_equation_atlas (T := T) H dim solve ref correct ticket pass U idx sub i d D can
    f cover hp e he (fun j => vanishes ((F j).map (specializeGraphParameter z))) left right fi fj
    (fun j => (sectionGlueParam_spec _ _ _ _ _ z).mp (passed j)) z E w hit ⟨a,x,ι,full,rel,eq,hg⟩
#print axioms negative_of_parametric_charts
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
