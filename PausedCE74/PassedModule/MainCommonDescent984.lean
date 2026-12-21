import MainOverlapVanish984
import MainCommonFrame984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainCommonDescent984 {K L Ω I : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [IsProper π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (he : 0 < e)
    {m c : ℕ} (z : Fin c → L) (E : Fin F.r → List (Formula K (Fin m ⊕ Fin c)))
    (p q r s : Fin m)
    (test : ∀ j, Query.holds id (sectionGlueParam (E j) p q r s) (algebraMap L Ω ∘ z)) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    ∀ (a : ∀ j, imageRing π (F.U j)), (a F.i : X.functionField) ≠ 0 →
      ∀ (W : X.Opens) [Nonempty W], IsAffineOpen W → (∀ j, W ≤ F.U j) →
      ∀ x : Fin F.r → Fin m → imageRing π W,
      (∀ j, ∀ P ∈ (E j).map (specializeGraphParameter z), chartExpression (x j) P = 0) →
      (∀ j, (x j p : X.functionField) = (a j : X.functionField) ∧
        (x j q : X.functionField) = (a F.i : X.functionField) ∧ x j r = 1 ∧
        (x j s : X.functionField) = f j / f F.i) →
      RegularCanonicalCover934 π g ∧ ∀ dim, NegativeSectionProof π dim := by
  letI := baseField π
  letI := F.ne
  dsimp only
  intro a nz W inst aff le x van pos
  have reg : frameRegular934 π g F e := by
    refine frameRegularOfMatching934 π g F e a nz ?_
    intro j
    obtain ⟨hp,hq,hr,hs⟩ := pos j
    exact mainOverlapCross984 π g F e F.i j W aff (le F.i) (le j) z (E j) p q r s
      (test j) (a F.i) (a j) (x j) (van j) hp hq hr hs
  have cert : RegularCanonicalCover934 π g :=
    .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩
  exact ⟨cert,fun dim => cert.negative dim⟩

#print axioms mainCommonDescent984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
