import AtlasSectionDataFromFormulas19
import AtlasSectionDataFromUnitQuery19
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
def chartRelations19 {L F : Type} [Field L] [Field F] [Algebra K L] [Algebra L F]
    {r p c m : ℕ} (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q : Fin r → Formula K (Fin p ⊕ Fin c)) (z : Fin c → L)
    (A : Fin r → Subalgebra L F) (h : Fin r → Fˣ) (e : ℕ) (i : Fin r)
    (dx : Fin r → Fin m → KaehlerDifferential L F) : Prop :=
  ∃ (x : ∀ j, Fin p → A j) (T : Fin r → Matrix (Fin m) (Fin m) F),
    (∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤) ∧
    (∀ j, relations (x j) ((E j).map (specializeGraphParameter z))) ∧
    let num := fun j => chartExpression (x j) (specializeGraphParameter z (P j))
    let den := fun j => chartExpression (x j) (specializeGraphParameter z (Q j))
    (∀ j k, dx j k = ∑ l, T j l k • dx i l) ∧
      ∀ j, (num j : F) * (h j : F) * (T j).det ^ e * (den i : F) =
        (num i : F) * (h i : F) * (den j : F)
theorem sectionDataByQuery19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    {p : ℕ}
    (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q W : Fin r → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    (pass : Query.holds id (overlapConj 1 fun j => regularSectionQuery19 (E j) (P j) (Q j) (W j))
      (algebraMap L Ω ∘ z))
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
      chartRelations19 E P Q z (fun j => imageRing (equationBase H) (U j))
        (fun j => pivots (equationCoordinates H) (idx j)) e i
        (fun j l => D L (equationTarget H).functionField
          (algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (coords j l))) →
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
  refine sectionDataFromFormulas19 H z k N rels U ne idx sub i ui L₀ can m dim av aw cover hp
    e he coords δ S dual full span ?_
  obtain ⟨x,T,gen,rel,mat,cross⟩ := generic
  exact sectionDataFromUnitQuery19 E P Q W z pass
    (fun j => imageRing (equationBase H) (U j)) x gen rel
    (fun j => pivots (equationCoordinates H) (idx j)) e i
    (fun j l => D L (equationTarget H).functionField
      (algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (coords j l)))
    T mat cross
#print axioms sectionDataByQuery19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

