import MainImageOverlap984
import Q473Plus.Effect.ScaledFrames
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainFrameRatio984 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (i j : Fin F.r)
    (W : X.Opens) [Nonempty W] (wi : W ≤ F.U i) (wj : W ≤ F.U j) :
    letI := baseField π
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    f j / f i ∈ imageRing π W := by
  letI := baseField π
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  have norm := Classical.choose_spec (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  letI : Nonempty (projectiveOpen g (F.idx i)) := (F.idx i).property
  have pivot : (h i : X.functionField) / (h j : X.functionField) ∈ imageRing π W := by
    apply image_mono π (wi.trans (F.sub i))
    rw [projective_image π g (F.idx i)]
    exact Algebra.subset_adjoin (Set.mem_range_self (F.idx j))
  letI : Nonempty (F.U i ⊓ F.U j : X.Opens) := ⟨⟨genericPoint X,F.hp i,F.hp j⟩⟩
  have frame : (t j : X.functionField) / (t i : X.functionField) ∈ imageRing π W := by
    apply image_mono π (le_inf wi wj)
    obtain ⟨a,ha,_⟩ := scaled_transition F.D F.U F.f (genericPoint X) F.hp
      (RingEquiv.refl X.functionField) (chartFactor h t (0,1)) norm i j
    refine ⟨a,(eq_div_iff (t i).ne_zero).mpr ?_⟩
    have form (k) : chartFactor h t (0,1) k = (t k : X.functionField) := by simp [chartFactor]
    rw [form i,form j] at ha
    exact ha
  have fac (k) : chartFactor h t (-1,e) k =
      (h k : X.functionField)⁻¹ * (t k : X.functionField)^e := by
    simp [chartFactor]
  change chartFactor h t (-1,e) j / chartFactor h t (-1,e) i ∈ imageRing π W
  rw [fac j,fac i,show (h j : X.functionField)⁻¹ * (t j : X.functionField)^e /
      ((h i : X.functionField)⁻¹ * (t i : X.functionField)^e) =
      (h i : X.functionField) / (h j : X.functionField) *
        ((t j : X.functionField) / (t i : X.functionField))^e by
          rw [div_pow]
          simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
          ring]
  exact (imageRing π W).mul_mem pivot ((imageRing π W).pow_mem frame e)

theorem mainFrameUnit984 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) (i j : Fin F.r)
    (W : X.Opens) [Nonempty W] (wi : W ≤ F.U i) (wj : W ≤ F.U j) :
    letI := baseField π
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    ∃ u : (imageRing π W)ˣ, ((u : imageRing π W) : X.functionField) = f j / f i := by
  letI := baseField π
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  have nz (k) : f k ≠ 0 := (h k ^ (-1 : ℤ) * t k ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  have ne := div_ne_zero (nz j) (nz i)
  have back : (f j / f i)⁻¹ ∈ imageRing π W := by
    rw [inv_div]
    exact mainFrameRatio984 π g F e j i W wj wi
  let u : (imageRing π W)ˣ :=
    { val := ⟨f j / f i,mainFrameRatio984 π g F e i j W wi wj⟩
      inv := ⟨_,back⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ ne) }
  exact ⟨u,rfl⟩

#print axioms mainFrameUnit984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

