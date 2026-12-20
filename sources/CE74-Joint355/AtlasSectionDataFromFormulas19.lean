import AtlasSectionCleared19
import AtlasSectionDerivativeDual19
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
theorem sectionDataFromFormulas19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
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
    ∀ (coords : ∀ j, Fin m → Γ(equationTarget H,U j))
      (δ : ∀ j, Fin m → Derivation L Γ(equationTarget H,U j) Γ(equationTarget H,U j))
      (S : ∀ j, Set Γ(equationTarget H,U j)),
      (∀ j k l, δ j k (coords j l) = if l = k then 1 else 0) →
      (∀ j, Algebra.adjoin L (S j) = ⊤) →
      (∀ j, ∀ y ∈ S j, D L Γ(equationTarget H,U j) y ∈
        Submodule.span Γ(equationTarget H,U j) (Set.range (fun k => D L Γ(equationTarget H,U j) (coords j k)))) →
      (let F := (equationTarget H).functionField
       let A := fun j => imageRing (equationBase H) (U j)
       let h := fun j => pivots (equationCoordinates H) (idx j)
       let dx := fun j l => D L F (algebraMap Γ(equationTarget H,U j) F (coords j l))
       ∃ (num den inv : ∀ j, A j) (T : Fin r → Matrix (Fin m) (Fin m) F),
          (∀ j, den j * inv j = 1) ∧ (num i : F) ≠ 0 ∧
          (∀ j k, dx j k = ∑ l, T j l k • dx i l) ∧
           ∀ j, (num j : F) * (h j : F) * (T j).det ^ e * (den i : F) =
             (num i : F) * (h i : F) * (den j : F)) →
      Nonempty (SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
        (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) := by
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  intro coords δ S dual full span generic
  choose B hB using fun j => coordinate_basis19 (coords j) (δ j) (dual j) (S j) (full j) (span j)
  refine ⟨sectionFourDifferentials19 H z k N rels U ne idx sub i ui L₀ can m dim av aw cover hp
    e he B coords hB ?_⟩
  let F := (equationTarget H).functionField
  let A := fun j => imageRing (equationBase H) (U j)
  let h := fun j => pivots (equationCoordinates H) (idx j)
  let basis := fun j => overlapBasis F (nonZeroDivisors Γ(equationTarget H,U j)) (B j)
  obtain ⟨num,den,inv,T,hu,nz,mat,cross⟩ := generic
  have exp : ∀ j k, basis j k = ∑ l, T j l k • basis i l := by
    intro j k
    have ht (a : Fin r) (l : Fin m) : basis a l =
        D L F (algebraMap Γ(equationTarget H,U a) F (coords a l)) :=
      overlapBasis_D F (nonZeroDivisors Γ(equationTarget H,U a)) (B a) (coords a) (hB a) l
    simp only [ht]
    exact mat j k
  exact cleared_sections19 A num den inv hu i h e basis T exp cross nz _
#print axioms sectionDataFromFormulas19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
