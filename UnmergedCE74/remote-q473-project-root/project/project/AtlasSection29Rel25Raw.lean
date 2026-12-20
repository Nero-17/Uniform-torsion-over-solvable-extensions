import AtlasSection29Rel24Values
import AtlasSection25Raw
import AtlasSection24Values
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {b c r p m : ℕ}
def CrossCode22.RawRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    : Prop :=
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
        (∀ j, a (B j) ≠ 0) ∧
        (∀ j t, algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (x j t) * a (B j) = a (A j t)) ∧
        (∀ j, ev (code.H j) = (h j : (equationTarget H).functionField) * ev code.D)

theorem CrossCode22.valuesRelative29 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (passP : ∀ j, Query.holds id (fractionQuery23 (test.E code.i) (A j) (B j)
      (test.P j) (code.P j) code.D) (algebraMap L Ω ∘ z))
    (passQ : ∀ j, Query.holds id (fractionQuery23 (test.E code.i) (A j) (B j)
      (test.Q j) (code.Q j) code.D) (algebraMap L Ω ∘ z))
    (raw : code.RawRelative29 test S N H z A B) :
    code.ValuesRelative29 test S N H z :=
  code.baseValuesRelative29 test S N H z A B passP passQ raw
#print axioms CrossCode22.valuesRelative29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

