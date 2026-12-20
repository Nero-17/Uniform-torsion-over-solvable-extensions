import AtlasSectionFourDetCharts19
import Q473Plus.Effect.DeterminantNorm
import AtlasSectionFrameDetCross19
import AtlasSectionFourCharts19
import AtlasSectionCanonicalCoords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
noncomputable def sectionFourTransitions19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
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
    (A : Transitions U)
    (can : fixedCanonical (equationBase H) A.line)
    {m : ℕ} {V₀ : Type} [AddCommGroup V₀] [Module (equationTarget H).functionField V₀]
    (b₀ : Fin r → Module.Basis (Fin m) (equationTarget H).functionField V₀)
    (det :
      letI := ne
      letI : ∀ j l, Nonempty (U j ⊓ U l : (equationTarget H).Opens) := fun _ _ => affine_meet_nonempty
      ∀ j l, (equationTarget H).germToFunctionField (U j ⊓ U l) (A.val j l) =
        (b₀ l).det (b₀ j))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (he : 0 < e)
    (generic :
    letI := baseField (equationBase H)
    letI := ne
    let A := fun j => imageRing (equationBase H) (U j)
    let h := fun j => pivots (equationCoordinates H) (idx j)

    let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
    letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
    letI := (baseRing (equationBase H) V).toAlgebra
    let x := fun j : Fin b => imageEquiv (equationBase H) V ((equationCoordinates H).app _ (coordRatio j k))
    ∃ (a : ∀ j, A j) (den : (equationTarget H).functionField),
      (a i : (equationTarget H).functionField) * den =
        ((chartExpression x (specializeGraphParameter z N) : imageRing (equationBase H) V) :
          (equationTarget H).functionField) ∧
      ∀ j, (a j : (equationTarget H).functionField) * (h j : (equationTarget H).functionField) *
          ((b₀ i).det (b₀ j)) ^ e = (a i : (equationTarget H).functionField) * (h i : (equationTarget H).functionField)) :
    SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) := by
  refine sectionFourDetCharts19 H z k N rels U ne idx sub i ui A.line can A.triv cover hp e he ?_
  letI := baseField (equationBase H)
  letI := ne
  letI : ∀ j l, Nonempty (U j ⊓ U l : (equationTarget H).Opens) := fun _ _ => affine_meet_nonempty
  obtain ⟨a,den,ha,glue⟩ := generic
  refine ⟨a,den,ha,fun j => (b₀ i).det (b₀ j),?_,glue⟩
  intro j
  have change := determinant_norm A hp b₀ (b₀ j) det j i
  change (b₀ j).det (b₀ j) • _ = (b₀ i).det (b₀ j) • _ at change
  rw [Module.Basis.det_self,one_smul] at change
  exact change
#print axioms sectionFourTransitions19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
