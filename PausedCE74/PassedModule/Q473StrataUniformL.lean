import AtlasSourceIntegral
import AtlasSection27Geo
import AtlasSection25PivotRaw
import AtlasSection25Raw
import AtlasSection24Values
import AtlasSection22Values
import AtlasSection22Fractions
import AtlasSection22Code
import AtlasSection21Coordinates
import Q473StrataUniformB
import AtlasSectionGeneric19
import AtlasSourceCommonRationalHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
open Module KaehlerDifferential
section
variable [Algebra K ℂ]
def CrossCode22.fixedTransitionData {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (code : CrossCode22 K r p c) (test : SectionTest21 K r p m c)

    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]    (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin r → Formula K (Fin p ⊕ Fin c))
    (U' V' : Fin r → Formula K (Fin p ⊕ Fin c))
    (t : Transition27 K r p c) : Prop :=
    ∃ (k : Fin b) (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))

    (ui : U code.i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (dim : topologicalKrullDim (equationTarget H) = m)
    (av : ∀ j, IsAffineOpen (U j))
    (aw : ∀ j l, IsAffineOpen (U j ⊓ U l))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (he : 0 < code.e)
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
      let h := fun j => pivots (equationCoordinates H) (idx j)
      let a := fun v => algebraMap Γ(equationTarget H,U code.i) (equationTarget H).functionField
        (chartExpression (x code.i) (specializeGraphParameter (K := K) z v))

      (∀ j l, a (t.Y j l) ≠ 0) ∧
      (∀ j l, algebraMap Γ(equationTarget H,U j) (equationTarget H).functionField (x j l) * a (t.Y j l) = a (t.X j l)) ∧
      (∀ j, a (t.W j) ≠ 0) ∧
      (∀ j, (h j : (equationTarget H).functionField) * a (t.W j) = a (t.Z j))

end
theorem sectionSpecializeFixedTransition27 [Algebra K ℂ] {c b r p m : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (test : SectionTest21 K r p m c) (code : CrossCode22 K r p c)

    (l₀ l₁ : Fin b → Fin c) (k : Fin b)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L)
    (num : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (den : Fin r → Formula K (Fin p ⊕ Fin c))
    (U V : Fin r → Formula K (Fin p ⊕ Fin c))
    (trans : Transition27 K r p c)
    (ask : ∀ u, Query.holds id (trans.ask (test.E code.i) num den U V u)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (pivot : Query.holds id (pivotQuery25 (test.E code.i) code.H U V code.D)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (passP : ∀ u, Query.holds id (fractionQuery23 (test.E code.i) (num u) (den u)
      (test.P u) (code.P u) code.D) (algebraMap L (AlgebraicClosure K) ∘ y))
    (passQ : ∀ u, Query.holds id (fractionQuery23 (test.E code.i) (num u) (den u)
      (test.Q u) (code.Q u) code.D) (algebraMap L (AlgebraicClosure K) ∘ y))
    (detPass : Query.holds id (detQuery22 (test.E code.i) (test.V code.i) (fun j l => num j (test.f j l)) (fun j _ => den j) code.T code.D)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (joint : Query.holds id
      (.both (.both (markedPair (T j) l₀ l₁ k) (.both (code.query test) test.query))
        (.both (liveJacobianParam T G B D) (projectiveParam T j)))
      (fun u => (y u : AlgebraicClosure K))) :
    let H := fun k => (T k).map (specializeGraphParameter y)
    ∀ [geo : GeometricallyIntegral (equationBase H)],
      letI : IsIntegral (equationTarget H) := GeometricallyIntegral.isIntegral_of_subsingleton (f := equationBase H)
      IsIntegral (equationTarget H) ∧ (
      (∀ [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        code.fixedTransitionData test H y num den U V trans) →
      0 < m ∧ topologicalKrullDim (equationTarget H) = m ∧ NegativeSectionProof (equationBase H) m) := by
  classical
  intro H geo
  letI integ : IsIntegral (equationTarget H) := GeometricallyIntegral.isIntegral_of_subsingleton (f := equationBase H)
  refine ⟨integ, ?_⟩
  intro real
  obtain ⟨⟨marks,cross,ok⟩,check⟩ := joint
  obtain ⟨p₀,q₀,ne⟩ := (markedPair_spec (Ω := AlgebraicClosure K) (T j) l₀ l₁ k y).mp marks
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.1).mp check.2
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  obtain ⟨dim,pos,eq⟩ := markedPair_dimension (fieldDecision decideAtlas α field hf) ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass j hj
    (y ∘ l₀) (y ∘ l₁) p₀ q₀ k ne
  let S := fun j l => num j (test.f j l)
  let N := fun j (_ : Fin m) => den j
  have raw : code.GeoRaw27 test S N H y num den U V trans := by
    obtain ⟨k₀,opens,ne₀,idx,sub,ui,L₀,can,dm,av,aw,cover,hp,he,data⟩ := real
    obtain ⟨x,full,rel,vals⟩ := data
    exact ⟨k₀,opens,ne₀,idx,sub,code.i,rfl,ui,L₀,can,dm,av,aw,cover,hp,code.e,rfl,he,
      x,full,rel,rfl,rfl,vals⟩
  obtain ⟨hd,neg⟩ := sectionSpecializeRealizedAtDimension (Ω := AlgebraicClosure K) test y T H
    (fun _ => rfl) patches ok (test.realizes_of_coordinates H y (Ω := AlgebraicClosure K) ok
      (code.coordinates test H y (Ω := AlgebraicClosure K) cross
        (code.toChart test H y (Ω := AlgebraicClosure K) ok
          (code.toFractions test S N H y (Ω := AlgebraicClosure K) detPass
            (code.values25 test S N H y (Ω := AlgebraicClosure K) num den passP passQ
              (code.toRaw25 test S N H y num den U V (Ω := AlgebraicClosure K) pivot
                (code.toPivot27 test S N H y num den U V trans (Ω := AlgebraicClosure K) ask raw)))))))
  have same : (dim : WithBot ENat) = (m : WithBot ENat) := eq.symm.trans hd
  have hm : dim = m := by exact_mod_cast same
  exact ⟨hm ▸ pos, hd, neg⟩
#print axioms sectionSpecializeFixedTransition27
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags





