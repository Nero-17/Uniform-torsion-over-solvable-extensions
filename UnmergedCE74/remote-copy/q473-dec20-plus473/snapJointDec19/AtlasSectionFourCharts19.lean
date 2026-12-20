import AtlasSectionFour19
import AtlasSectionCanonicalCoords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
noncomputable def sectionFourCharts19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (D : (equationTarget H).Modules)
    (can : fixedCanonical (equationBase H) D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (he : 0 < e)
    (generic :
    letI := baseField (equationBase H)
    letI := ne
    let A := fun j => imageRing (equationBase H) (U j)
    let h := fun j => pivots (equationCoordinates H) (idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
    let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
    letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
    letI := (baseRing (equationBase H) V).toAlgebra
    let x := fun j : Fin b => imageEquiv (equationBase H) V ((equationCoordinates H).app _ (coordRatio j k))
    ∃ (a : ∀ j, A j) (den : (equationTarget H).functionField),
      (a i : (equationTarget H).functionField) * den =
        ((chartExpression x (specializeGraphParameter z N) : imageRing (equationBase H) V) :
          (equationTarget H).functionField) ∧
      ∀ j, (a j : (equationTarget H).functionField) * chartFactor h t (-1,e) i =
        (a i : (equationTarget H).functionField) * chartFactor h t (-1,e) j) :
    SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) := by
  refine sectionChartOfCanonical H z k N _ _ _ _ _ rels U ne idx sub i ui D can f cover hp e he ?_
  dsimp only
  letI := baseField (equationBase H)
  obtain ⟨a,den,ha,cross⟩ := generic
  exact ⟨a,den,ha,fun j => sectionFour19_generic (K := K) z _ _ _ _ (cross j)⟩
#print axioms sectionFourCharts19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
