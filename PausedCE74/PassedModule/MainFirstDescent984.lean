import MainCommonDescent984
import MainUnitTest984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainFirstDescent984 {K L Ω I : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [IsProper π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (he : 0 < e)
    {m c : ℕ} (z : Fin c → L) (E : Fin F.r → List (Formula K (Fin m ⊕ Fin c)))
    {n : ℕ} (B : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (point : Query.holds id (sectionPointQuery B w) (algebraMap L Ω ∘ z))
    (p q r s : Fin m)
    (test : ∀ j, Query.holds id (sectionGlueParam (E j) p q r s) (algebraMap L Ω ∘ z)) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    ∀ (a : ∀ j, imageRing π (F.U j)), ∀ b : Fin n → imageRing π (F.U F.i),
      Algebra.adjoin L (Set.range b) = ⊤ →
      relations b (B.map (specializeGraphParameter z)) →
      chartExpression b (specializeGraphParameter z w) = a F.i →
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
  intro a b full rel read W inst aff le x van pos
  obtain ⟨t,u,zero,inv⟩ := (mainPointInverse984 z B w).mp point
  obtain ⟨v,hv⟩ := (patch_points b full _ rel t).mp zero
  have et : (fun i => v (b i)) = t := funext hv
  have eval : v (a F.i) * u = 1 := by
    rw [← read,expression_map]
    rw [← et] at inv
    exact inv
  have nz : (a F.i : X.functionField) ≠ 0 := by
    intro hz
    have hz' : a F.i = 0 := Subtype.ext hz
    rw [hz',map_zero,zero_mul] at eval
    exact zero_ne_one eval
  exact mainCommonDescent984 π g F e he z E p q r s test a nz W aff le x van pos

#print axioms mainFirstDescent984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
