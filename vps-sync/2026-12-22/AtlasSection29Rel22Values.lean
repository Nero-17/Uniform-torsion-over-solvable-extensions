import AtlasSection29Rel22Fractions
import AtlasSection22Values
import AtlasSection22Fractions
import AtlasSection22DetQuery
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
def CrossCode22.ValuesRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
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
      (∀ j l, a (N j l) ≠ 0) ∧
        (∀ j l, w j l * a (N j l) = a (S j l)) ∧
        let ev := fun v => ((chartExpression (y i) (specializeGraphParameter z v) :
          imageRing (equationBase H) (U i)) : (equationTarget H).functionField)
        ev code.D ≠ 0 ∧
        (∀ j, ev (code.P j) = P j * ev code.D) ∧
        (∀ j, ev (code.Q j) = Q j * ev code.D) ∧
        (∀ j, ev (code.H j) = (h j : (equationTarget H).functionField) * ev code.D) 

theorem CrossCode22.toFractionsRelative29 {L : Type} [Field L] [Algebra K L]
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D) (algebraMap L Ω ∘ z))
    (raw : code.ValuesRelative29 test S N H z) : code.FractionsRelative29 test H z := by
  obtain ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,data⟩ := raw
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra L Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower L Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  obtain ⟨x,full,rel,hn,eq,hd,hP,hQ,hh⟩ := data
  refine ⟨k,U,ne,idx,sub,i,hi,ui,L₀,can,dim,av,aw,cover,hp,e,heq,he,x,full,rel,S,N,hn,eq,
    hd,hP,hQ,hh,?_⟩
  subst i
  let R := Γ(equationTarget H,U code.i)
  let F := (equationTarget H).functionField
  let A := imageRing (equationBase H) (U code.i)
  let y := fun t => imageEquiv (equationBase H) (U code.i) (x code.i t)
  have ev (q : Formula L (Fin p)) :
      ((chartExpression y q : A) : F) = algebraMap R F (chartExpression (x code.i) q) := by
    induction q with
    | var j => rfl
    | coeff b =>
      exact (IsScalarTower.algebraMap_apply L R F b)
    | add a b ha hb | sub a b ha hb | mul a b ha hb =>
      simp only [chartExpression,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_mul,
        map_add,map_sub,map_mul,ha,hb]
  have yes := (detQuery22_iff (Ω := Ω) z (test.E code.i) (test.V code.i) S N code.T code.D
    (x code.i) (full code.i) (rel code.i) (IsFractionRing.injective R F) hn).mp pass
  intro j
  exact (ev (specializeGraphParameter z (code.T j))).trans
    ((yes j).trans (congrArg (fun t => _ * t) (ev (specializeGraphParameter z code.D)).symm))
#print axioms CrossCode22.toFractionsRelative29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


