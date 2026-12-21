import MainOpenMatch984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainAffineGlue984 {L Ω I : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [IsProper π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (he : 0 < e) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    let A := fun k => imageRing π (F.U k)
    ∀ a : ∀ j, A j, (a F.i : X.functionField) ≠ 0 →
      (∀ (j : Fin F.r) (W : X.Opens) [Nonempty W], IsAffineOpen W →
        ∀ (wi : W ≤ F.U F.i) (wj : W ≤ F.U j),
        let C := imageRing π W
        let ai : C := ⟨(a F.i : X.functionField),image_mono π wi (a F.i).property⟩
        let aj : C := ⟨(a j : X.functionField),image_mono π wj (a j).property⟩
        ∀ u : Cˣ, ((u : C) : X.functionField) = f j / f F.i →
          ∀ v : C →ₐ[L] Ω, v aj = v ai * v (u : C)) →
      RegularCanonicalCover934 π g ∧ ∀ dim, NegativeSectionProof π dim := by
  letI := baseField π
  letI := F.ne
  dsimp only
  intro a nz test
  have reg : frameRegular934 π g F e := by
    refine frameRegularOfMatching934 π g F e a nz ?_
    intro j
    let V := F.U F.i ⊓ F.U j
    have hv : genericPoint X ∈ (V : Set X) := ⟨F.hp F.i,F.hp j⟩
    obtain ⟨_,⟨W,aff,rfl⟩,hw,sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
    letI : Nonempty W := ⟨⟨genericPoint X,hw⟩⟩
    have wi : W ≤ F.U F.i := fun _ h => (sub h).1
    have wj : W ≤ F.U j := fun _ h => (sub h).2
    exact (mainOpenMatch984 (Ω := Ω) π g F e F.i j W aff wi wj (a F.i) (a j)).mp
      (test j W aff wi wj)
  have cert : RegularCanonicalCover934 π g :=
    .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩
  exact ⟨cert,fun dim => cert.negative dim⟩

#print axioms mainAffineGlue984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

