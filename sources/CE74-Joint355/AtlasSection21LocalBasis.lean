import AtlasSection21Coefficients
import AtlasSection21Cross
import AtlasSectionDataByFrame19
import AtlasSectionEquations
import AtlasSectionDataByQuery19
import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
theorem sectionDataByLocalBasis21 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    {p : ℕ}
    (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q W : Fin r → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    (m : ℕ) (f : Fin r → Fin m → Fin p)
    (V : Fin r → Fin m → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : ∀ j, Fin p → Fin (E j).length → Formula K (Fin p ⊕ Fin c))
    (A : Fin r → Fin p → Fin m → Formula K (Fin p ⊕ Fin c))
    (pass : Query.holds id (.both
      (overlapConj 1 fun j => regularSectionQuery19 (E j) (P j) (Q j) (W j))
      (overlapConj 1 fun j => frameTest19 (E j) (f j) (V j) (B j) (A j))) (algebraMap L Ω ∘ z))
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (dim : topologicalKrullDim (equationTarget H) = m)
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
    ∀ (x : ∀ j, Fin p → Γ(equationTarget H,U j)),
      (∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤) →
      (∀ j, relations (x j) ((E j).map (specializeGraphParameter z))) →
      ∀ (D₀ : ∀ j, Module.Basis (Fin m) Γ(equationTarget H,U j)
          (KaehlerDifferential L Γ(equationTarget H,U j)))
        (a : Fin r → (equationTarget H).functionField),
      (∀ j l, D₀ j l = D L Γ(equationTarget H,U j) (x j (f j l))) →
      let d := fun j => overlapBasis (equationTarget H).functionField
        (nonZeroDivisors Γ(equationTarget H,U j)) (D₀ j)
      let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
      let h := fun j => pivots (equationCoordinates H) (idx j)
      (∀ j, a j * ((chartExpression (y j) (specializeGraphParameter z (Q j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField) =
        ((chartExpression (y j) (specializeGraphParameter z (P j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField)) →
      (∀ j, a j * (h j : (equationTarget H).functionField) * ((d i).det (d j)) ^ e =
        a i * (h i : (equationTarget H).functionField)) →
      Nonempty (SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
        (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) := by
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  intro x full rel D₀ a hd d y h coeff glue
  exact sectionDataByCoefficients21 E P Q W H z k N m f V B A pass rels U ne idx sub i ui L₀ can
    dim av aw cover hp e he x full rel d a
    (fun j l => overlapBasis_D (equationTarget H).functionField
      (nonZeroDivisors Γ(equationTarget H,U j)) (D₀ j) (x j ∘ f j) (hd j) l) coeff glue
#print axioms sectionDataByLocalBasis21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
