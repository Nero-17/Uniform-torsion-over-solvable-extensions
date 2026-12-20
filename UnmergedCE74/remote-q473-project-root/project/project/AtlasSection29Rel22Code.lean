import AtlasSection29Anchor
import AtlasSection22Code
import AtlasSection21Coordinates
import AtlasSection22Cross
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
variable {b c r p m : ℕ}
def CrossCode22.ChartRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))] : Prop :=
    ∃ (k : Fin b) (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r) (_ : i = code.i)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (dim : topologicalKrullDim (equationTarget H) = m)
    (av : ∀ j, IsAffineOpen (U j))
    (aw : ∀ j l, IsAffineOpen (U j ⊓ U l))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (_ : e = code.e) (he : 0 < e)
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
      let h := fun j => pivots (equationCoordinates H) (idx j) / pivots (equationCoordinates H) (idx i)
      let P := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.P j)) :
        imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
      let Q := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.Q j)) :
        imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
      let dx := fun j l => KaehlerDifferential.D L (equationTarget H).functionField
        (algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (x j (test.f j l)))
      ∃ T : Fin r → Matrix (Fin m) (Fin m) (equationTarget H).functionField,
        (∀ j l, dx j l = ∑ k, T j k l • dx i k) ∧
        let ev := fun v => ((chartExpression (y i) (specializeGraphParameter z v) :
          imageRing (equationBase H) (U i)) : (equationTarget H).functionField)
        ev code.D ≠ 0 ∧
        (∀ j, ev (code.P j) = P j * ev code.D) ∧
        (∀ j, ev (code.Q j) = Q j * ev code.D) ∧
        (∀ j, ev (code.H j) = (h j : (equationTarget H).functionField) * ev code.D) ∧
        (∀ j, ev (code.T j) = (T j).det * ev code.D)

theorem CrossCode22.coordinatesRelative29 {L : Type} [Field L] [Algebra K L]
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id (code.query test) (algebraMap L Ω ∘ z))
    (raw : code.ChartRelative29 test H z) : test.CoordinateCover H z := by
  obtain ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,data⟩ := raw
  subst i e
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,T,mat,hd,hP,hQ,hh,ht⟩ := data
  refine ⟨k,U,ne,idx,sub,code.i,ui,L₀,can,dim,av,aw,cover,hp,code.e,he,x,full,rel,T,mat,?_⟩
  let i := code.i
  let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
  have img := section_equations_image (equationBase H) (U i)
    ((test.E i).map (specializeGraphParameter z)) (x i) ⟨full i,rel i⟩
  let h := fun j => (pivots (equationCoordinates H) (idx j) : (equationTarget H).functionField)
  let P := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.P j)) :
    imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
  let Q := fun j => ((chartExpression (y j) (specializeGraphParameter z (test.Q j)) :
    imageRing (equationBase H) (U j)) : (equationTarget H).functionField)
  refine (crossScale28 P Q h (fun j => (T j).det) code.e code.i (↑((pivots (equationCoordinates H) (idx code.i))⁻¹) : (equationTarget H).functionField)
    ((pivots (equationCoordinates H) (idx code.i))⁻¹).ne_zero).mp ?_
  exact (crossFamily22_iff (Ω := Ω) z (test.E i) code.P code.Q code.H code.T code.D
    code.e i (y i) img.1 img.2 (imageRing (equationBase H) (U i)).val.toRingHom
    Subtype.val_injective _ _ _ _ _ hd hP hQ hh ht rfl).mp pass
#print axioms CrossCode22.coordinatesRelative29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags




