import Q473Plus.Effect.DifferentialAffineFrames
import Q473Plus.Effect.RawWedge
import Q473Plus.Effect.RelativeForms
import Q473Plus.Effect.LocalFrameBijective
import Q473Plus.Effect.AlternatingScalar
import Q473Plus.Effect.AffineStalkBasis
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem fixed_canonical_exists {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] [CharZero K]
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] :
    ∃ D, fixedCanonical π D := by
  obtain ⟨n,dim,_⟩ := function_field_dimension π
  let M := relativeForms π
  let L := wedgeSheaf M n
  let w := wedgeSections M n
  have frames := differential_open_frames π n dim M (relativeD π) (relativeD_bijective π)
  refine ⟨L,?_,n,M,dim,⟨relativeD π,relativeD_bijective π⟩,?_,w,wedgeUniversal M n⟩
  · intro x
    obtain ⟨U,hx,_,s,basis⟩ := frames x
    choose b hb using basis
    exact ⟨U,hx,local_frame_of_bijective L U (w.value U s)
      (alternating_scalar_bijective w (wedgeUniversal M n) U s b hb)⟩
  · intro x
    obtain ⟨U,hx,_,s,basis⟩ := frames x
    exact ⟨U,hx,s,affine_stalk_basis M s (fun W h _ => basis W h)⟩
end Q473Plus.Effect.Payload
