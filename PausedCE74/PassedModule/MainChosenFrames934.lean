import MainRegularCanonical934
import AtlasSectionFinFrames19
import Q473Plus.Effect.FixedCanonicalExists

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [CharZero L] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [Smooth π] [IsClosedImmersion (prod.lift π g)]

structure CanonicalFrames934 (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I) where
  D : X.Modules
  can : fixedCanonical π D
  r : ℕ
  U : Fin r → X.Opens
  ne : ∀ j, Nonempty (U j)
  idx : Fin r → live g
  sub : ∀ j, U j ≤ projectiveOpen g (idx j)
  i : Fin r
  f : ∀ j, SheafOfModules.over D (U j) ≅ SheafOfModules.unit _
  cover : iSup U = ⊤
  hp : ∀ j, genericPoint X ∈ U j

include π g in
theorem canonicalFramesExist934 : Nonempty (CanonicalFrames934 π g) := by
  obtain ⟨D,can⟩ := fixed_canonical_exists π
  obtain ⟨k⟩ := has_live g
  obtain ⟨r,U,ne,idx,sub,i,_,f,cover,hp⟩ :=
    canonical_fin_frames19 π g D can k (live_point g k)
  exact ⟨⟨D,can,r,U,ne,idx,sub,i,f,cover,hp⟩⟩

noncomputable def chosenFrames934 := Classical.choice (canonicalFramesExist934 π g)

def frameRegular934 (F : CanonicalFrames934 π g) (e : ℕ) : Prop :=
  letI := F.ne
  letI := baseField π
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  ∃ s : X.functionField, s ≠ 0 ∧ ∀ j, s * chartFactor h t (-1,e) j ∈ imageRing π (F.U j)

theorem chosenCover934 (e : ℕ) (he : 0 < e)
    (reg : frameRegular934 π g (chosenFrames934 π g) e) :
    RegularCanonicalCover934 π g := by
  let F := chosenFrames934 π g
  exact .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩

#print axioms chosenCover934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
