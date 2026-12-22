import AtlasSection29Rel22Code
import AtlasSection22Fractions
import AtlasSection22Code
import AtlasSection22Tangent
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
def CrossCode22.FractionsRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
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
      let w := fun j l => algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField
        (x j (test.f j l))
      let a := fun v => algebraMap Γ(equationTarget H,U i) (equationTarget H).functionField
        (chartExpression (x i) (specializeGraphParameter (K := K) z v))
      ∃ S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c),
        (∀ j l, a (N j l) ≠ 0) ∧
        (∀ j l, w j l * a (N j l) = a (S j l)) ∧
        let T : Fin r → Matrix (Fin m) (Fin m) (equationTarget H).functionField :=
          fun j k l => a (transitionNumerator22 (test.V i k) (S j l) (N j l)) / a (N j l) ^ 2
        let ev := fun v => ((chartExpression (y i) (specializeGraphParameter z v) :
          imageRing (equationBase H) (U i)) : (equationTarget H).functionField)
        ev code.D ≠ 0 ∧
        (∀ j, ev (code.P j) = P j * ev code.D) ∧
        (∀ j, ev (code.Q j) = Q j * ev code.D) ∧
        (∀ j, ev (code.H j) = (h j : (equationTarget H).functionField) * ev code.D) ∧
        (∀ j, ev (code.T j) = (T j).det * ev code.D)

theorem CrossCode22.toChartRelative29 {L : Type} [Field L] [Algebra K L]
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (raw : code.FractionsRelative29 test H z) : code.ChartRelative29 test H z := by
  obtain ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,data⟩ := raw
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,S,N,hn,eq,rest⟩ := data
  let w := fun j l => algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField
    (x j (test.f j l))
  let a := fun v => algebraMap Γ(equationTarget H,U i) (equationTarget H).functionField
    (chartExpression (x i) (specializeGraphParameter (K := K) z v))
  let T : Fin r → Matrix (Fin m) (Fin m) (equationTarget H).functionField :=
    fun j k l => a (transitionNumerator22 (test.V i k) (S j l) (N j l)) / a (N j l) ^ 2
  rw [SectionTest21.query,Query.holds] at pass
  have frames := pass.2
  rw [overlapConj_base] at frames
  exact ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,x,full,rel,T,
    section_tangent22 z (test.E i) (test.f i) (test.V i) (test.B i) (test.A i)
      (x i) (full i) (rel i) (frames i) w S N hn eq,rest⟩
#print axioms CrossCode22.toChartRelative29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

