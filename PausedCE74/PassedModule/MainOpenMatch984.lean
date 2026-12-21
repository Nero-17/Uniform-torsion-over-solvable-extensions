import MainFrameRatio984
import MainActualParameters984
import AtlasSectionPointBack
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainOpenMatch984 {L Ω I : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (i j : Fin F.r)
    (W : X.Opens) [Nonempty W] (aff : IsAffineOpen W) (wi : W ≤ F.U i) (wj : W ≤ F.U j) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    let A := fun k => imageRing π (F.U k)
    let C := imageRing π W
    ∀ (a : A i) (b : A j),
      let a' : C := ⟨(a : X.functionField),image_mono π wi a.property⟩
      let b' : C := ⟨(b : X.functionField),image_mono π wj b.property⟩
      (∀ u : Cˣ, ((u : C) : X.functionField) = f j / f i →
        ∀ v : C →ₐ[L] Ω, v b' = v a' * v (u : C)) ↔
        (b : X.functionField) * f i = (a : X.functionField) * f j := by
  letI := baseField π
  letI := F.ne
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  let C := imageRing π W
  letI : Algebra.FiniteType L C := mainAffineImageFinite984 π W aff
  have nz : f i ≠ 0 := (h i ^ (-1 : ℤ) * t i ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  dsimp only
  intro a b
  let a' : C := ⟨(a : X.functionField),image_mono π wi a.property⟩
  let b' : C := ⟨(b : X.functionField),image_mono π wj b.property⟩
  have equiv (u : Cˣ) (hu : ((u : C) : X.functionField) = f j / f i) :
      b' = a' * (u : C) ↔ (b : X.functionField) * f i = (a : X.functionField) * f j := by
    constructor
    · intro he
      have eq : (b : X.functionField) = (a : X.functionField) * ((u : C) : X.functionField) :=
        congrArg (fun r : C => (r : X.functionField)) he
      rw [eq,hu,mul_assoc,div_mul_cancel₀ _ nz]
    · intro he
      apply Subtype.ext
      change (b : X.functionField) = (a : X.functionField) * ((u : C) : X.functionField)
      rw [hu,← mul_div_assoc]
      exact (eq_div_iff nz).mpr he
  constructor
  · intro test
    obtain ⟨u,hu⟩ := mainFrameUnit984 π g F e i j W wi wj
    apply (equiv u hu).mp
    by_contra hn
    obtain ⟨v,hv⟩ := section_geometric_value L Ω C _ (sub_ne_zero.mpr hn)
    apply hv
    rw [map_sub,map_mul]
    exact sub_eq_zero.mpr (test u hu v)
  · intro he u hu v
    change v b' = v a' * v (u : C)
    rw [(equiv u hu).mpr he,map_mul]

#print axioms mainOpenMatch984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

