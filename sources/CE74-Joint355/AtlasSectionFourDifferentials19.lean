import AtlasSectionDifferentialTransitions19
import AtlasSectionFourDetCharts19
import Q473Plus.Effect.DeterminantNorm
import AtlasSectionFrameDetCross19
import AtlasSectionFourCharts19
import AtlasSectionCanonicalCoords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
noncomputable def sectionFourDifferentials19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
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
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (m : ℕ) (dim : topologicalKrullDim (equationTarget H) = m)
    (av : ∀ j, IsAffineOpen (U j))
    (aw : ∀ j l, IsAffineOpen (U j ⊓ U l))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (he : 0 < e)
    :
    letI := ne
    letI := baseField (equationBase H)
    letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
    letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => affine_base_tower (equationBase H)
    letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
    ∀ (B : ∀ j, Basis (Fin m) Γ(equationTarget H,U j) (KaehlerDifferential L Γ(equationTarget H,U j)))
      (coords : ∀ j, Fin m → Γ(equationTarget H,U j)),
      (∀ j k, B j k = D L Γ(equationTarget H,U j) (coords j k)) →
    (let b₀ := fun j => overlapBasis (equationTarget H).functionField
        (nonZeroDivisors Γ(equationTarget H,U j)) (B j)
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
          ((b₀ i).det (b₀ j)) ^ e = (a i : (equationTarget H).functionField) * (h i : (equationTarget H).functionField)) →
    SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) := by
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  intro B coords hB generic
  have ex := differential_transitions19 (equationBase H) L₀ can m dim U av aw cover B coords hB
  let A := Classical.choose ex
  have hs := Classical.choose_spec ex
  exact sectionFourTransitions19 H z k N rels U ne idx sub i ui A hs.1
    (fun j => overlapBasis (equationTarget H).functionField
        (nonZeroDivisors Γ(equationTarget H,U j)) (B j)) hs.2 cover hp e he generic
#print axioms sectionFourDifferentials19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
