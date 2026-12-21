import MainFrameMatching934
import MainUnitTest984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem mainChangedFrame984 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (F : CanonicalFrames934 π g) (e : ℕ) (he : 0 < e)
    (u v : Fin F.r → X.functionFieldˣ) :
    letI := F.ne
    letI := baseField π
    let A := fun j => imageRing π (F.U j)
    let h := fun j => pivots g (F.idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let d := chartFactor u v (-1,e)
    let b := chartFactor (h * u) (t * v) (-1,e)
    ∀ a : ∀ j, A j, (a F.i : X.functionField) ≠ 0 →
      (∀ j, genericPoint X ∈ F.U j ⊓ F.U F.i →
        (a j : X.functionField) * d j * b F.i = (a F.i : X.functionField) * d F.i * b j) →
      RegularCanonicalCover934 π g := by
  letI := F.ne
  letI := baseField π
  dsimp only
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let d := chartFactor u v (-1,e)
  have hd (j) : d j ≠ 0 := (u j ^ (-1 : ℤ) * v j ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  have changeFac (j) : chartFactor (h * u) (t * v) (-1,e) j =
      chartFactor h t (-1,e) j * d j := by
    simp only [d,chartFactor,Pi.mul_apply,mul_zpow,Units.val_mul]
    ac_rfl
  intro a nz compat
  have reg : frameRegular934 π g F e := by
    refine frameRegularOfMatching934 π g F e a nz ?_
    intro j
    have eq := compat j ⟨F.hp j,F.hp F.i⟩
    rw [changeFac F.i,changeFac j] at eq
    apply mul_right_cancel₀ (mul_ne_zero (hd j) (hd F.i))
    calc
      _ = (a j : X.functionField) * d j * (chartFactor h t (-1,e) F.i * d F.i) := by ac_rfl
      _ = (a F.i : X.functionField) * d F.i * (chartFactor h t (-1,e) j * d j) := eq
      _ = _ := by ac_rfl
  exact .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩

#print axioms mainChangedFrame984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
