import MainComplexWitness984
import AtlasSectionFour19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem mainFourWitness984 {K : Type} [Field K] [Algebra K ℂ] {c b : ℕ}
    (z : Fin c → ℂ) {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [IsProper π]
    (refs : SchemeCitations) (dim : ℕ) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim) :
    Query.holds id (sectionGlueParam (sectionFour19 K c) 0 1 2 3) z ∧
    ∃ (F : CanonicalFrames934 π g) (e : ℕ), 0 < e ∧ (∀ j, IsAffineOpen (F.U j)) ∧
      letI := F.ne
      letI := baseField π
      let h := fun j => pivots g (F.idx j)
      let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
      let A := fun j => imageRing π (F.U j)
      ∃ (a : ∀ j, A j) (inv : X.functionField),
        (a F.i : X.functionField) * inv = 1 ∧
        ∀ j, ∃ y : Fin 4 → X.functionField,
          Query.holds id (vanishes ((sectionFour19 K c).map (specializeGraphParameter z))) y ∧
          y 0 = (a j : X.functionField) ∧ y 1 = (a F.i : X.functionField) ∧
          y 2 = chartFactor h t (-1,e) F.i ∧ y 3 = chartFactor h t (-1,e) j := by
  classical
  obtain ⟨F,e,he,aff,powers,_⟩ := mainComplexWitness984 π g refs dim hd dimension general
  refine ⟨sectionFour19_glue z,F,e,he,aff,?_⟩
  letI := F.ne
  letI := baseField π
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let A := fun j => imageRing π (F.U j)
  have reg : frameRegular934 π g F e := by simpa using powers 0
  obtain ⟨s,hs,hr⟩ := reg
  let a : ∀ j, A j := fun j => ⟨s * chartFactor h t (-1,e) j,hr j⟩
  have hn : (a F.i : X.functionField) ≠ 0 :=
    mul_ne_zero hs (show chartFactor h t (-1,e) F.i ≠ 0 from
      (h F.i ^ (-1 : ℤ) * t F.i ^ (e : ℤ) : X.functionFieldˣ).ne_zero)
  refine ⟨a,(a F.i : X.functionField)⁻¹,mul_inv_cancel₀ hn,?_⟩
  intro j
  exact sectionFour19_generic (K := K) z (a j : X.functionField) (a F.i : X.functionField)
    (chartFactor h t (-1,e) F.i) (chartFactor h t (-1,e) j)
    (mul_right_comm s _ _)

#print axioms mainFourWitness984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
