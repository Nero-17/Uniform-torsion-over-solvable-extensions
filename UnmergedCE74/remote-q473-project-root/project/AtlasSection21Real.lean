import AtlasSection21Model
import AtlasSection21LocalBasis
import AtlasSection21Glue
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
def SectionTest21.Realizes {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))] : Prop :=
    ∃ (k : Fin b) (U : Fin r → (equationTarget H).Opens)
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
    ,
    letI := ne
    letI := baseField (equationBase H)
    letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
    letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => affine_base_tower (equationBase H)
    letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
    ∃ (x : ∀ j, Fin p → Γ(equationTarget H,U j)),
      (∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤) ∧
      (∀ j, relations (x j) ((test.E j).map (specializeGraphParameter z))) ∧
      ∃ (D₀ : ∀ j, Module.Basis (Fin m) Γ(equationTarget H,U j)
          (KaehlerDifferential L Γ(equationTarget H,U j)))
        (a : Fin r → (equationTarget H).functionField),
      (∀ j l, D₀ j l = D L Γ(equationTarget H,U j) (x j (test.f j l))) ∧
      let d := fun j => overlapBasis (equationTarget H).functionField
        (nonZeroDivisors Γ(equationTarget H,U j)) (D₀ j)
      let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
      let h := fun j => pivots (equationCoordinates H) (idx j)
      (∀ j, a j * ((chartExpression (y j) (specializeGraphParameter z (test.Q j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField) =
        ((chartExpression (y j) (specializeGraphParameter z (test.P j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField)) ∧
      ∃ (base : Module.Basis (Fin m) (equationTarget H).functionField
          (KaehlerDifferential L (equationTarget H).functionField))
        (s : (equationTarget H).functionField),
      ∀ j, a j = s * ((d j).det base)^e / (h j : (equationTarget H).functionField)

theorem SectionTest21.charts {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (real : test.Realizes H z) :
    ∃ k : Fin b, Nonempty (SectionChartData H z k (.coeff 1)
      (fun _ : Fin r => sectionFour19 K c) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) := by
  obtain ⟨k,U,ne,idx,sub,i,ui,L₀,can,dim,av,aw,cover,hp,e,he,data⟩ := real
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,D₀,a,hd,coeff,base,s,val⟩ := data
  exact ⟨k,sectionDataByLocalBasis21 (Ω := Ω) test.E test.P test.Q test.W H z k (.coeff 1)
    m test.f test.V test.B test.A pass rels U ne idx sub i ui L₀ can dim av aw cover hp e he x full rel D₀ a hd
    coeff (basis_glue21 (fun j => overlapBasis (equationTarget H).functionField
      (nonZeroDivisors Γ(equationTarget H,U j)) (D₀ j)) base
      (fun j => pivots (equationCoordinates H) (idx j)) a e i s val)⟩
#print axioms SectionTest21.charts
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
