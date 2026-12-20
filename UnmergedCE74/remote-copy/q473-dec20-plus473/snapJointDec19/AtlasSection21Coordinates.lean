import AtlasSection21Real
import AtlasSection21Recover
import AtlasSection21RecoverGlue
import AtlasSection21RecoverUnit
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
def SectionTest21.CoordinateCover {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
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
      let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
      let h := fun j => pivots (equationCoordinates H) (idx j)
      let P := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.P j)) :
        imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
      let Q := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.Q j)) :
        imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
      let dx := fun j l => D L (equationTarget H).functionField
        (algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (x j (test.f j l)))
      ∃ T : Fin r → Matrix (Fin m) (Fin m) (equationTarget H).functionField,
        (∀ j l, dx j l = ∑ k, T j k l • dx i k) ∧
        ∀ j, P j * (h j : (equationTarget H).functionField) * (T j).det ^ e * Q i =
          P i * (h i : (equationTarget H).functionField) * Q j

theorem SectionTest21.realizes_of_coordinates {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (raw : test.CoordinateCover H z) : test.Realizes H z := by
  obtain ⟨k,U,ne,idx,sub,i,ui,L₀,can,dim,av,aw,cover,hp,e,he,data⟩ := raw
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,T,mat,cross⟩ := data
  obtain ⟨B,hB⟩ := test.recover z (fun j => Γ(equationTarget H,U j)) x full rel pass
  let d := fun j => overlapBasis (equationTarget H).functionField
    (nonZeroDivisors Γ(equationTarget H,U j)) (B j)
  let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
  let h := fun j => pivots (equationCoordinates H) (idx j)
  let P := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.P j)) :
    imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
  let Q := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.Q j)) :
    imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
  have hn (j : Fin r) : Q j ≠ 0 := by
    have img := section_equations_image (equationBase H) (U j)
      ((test.E j).map (specializeGraphParameter z)) (x j) ⟨full j,rel j⟩
    exact test.recoverUnit21 z pass j (y j) img.1 img.2 (imageRing (equationBase H) (U j)).val
  have det (j : Fin r) : (d i).det (d j) = (T j).det := by
    apply basis_det_of_expansion19
    have hd (a : Fin r) (l : Fin m) : d a l =
        D L (equationTarget H).functionField
          (algebraMap Γ(equationTarget H,U a) (equationTarget H).functionField (x a (test.f a l))) :=
      overlapBasis_D (equationTarget H).functionField (nonZeroDivisors Γ(equationTarget H,U a))
        (B a) (x a ∘ test.f a) (hB a) l
    intro l
    simp only [hd]
    exact mat j l
  obtain ⟨a,coeff,base,s,val⟩ := recover_glue21 d h P Q e i hn (fun j => by rw [det j]; exact cross j)
  exact ⟨k,U,ne,idx,sub,i,ui,L₀,can,dim,av,aw,cover,hp,e,he,x,full,rel,B,a,hB,coeff,base,s,val⟩
#print axioms SectionTest21.realizes_of_coordinates
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
