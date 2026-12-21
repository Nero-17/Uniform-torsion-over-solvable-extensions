import FrameMatrix105
open scoped Matrix
namespace Cartier473
variable {k U V ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
theorem frameVectorBack108 (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (v : ι → k) :
    frameMatrix105 B A T.symm *ᵥ (frameMatrix105 A B T *ᵥ v) = v := by
  have hv : (fun j => B.constr k v (B j)) = v := by
    funext j
    simp
  have h := frameRoundTrip105 A B T (B.constr k v)
  rw [hv] at h
  exact h

theorem frameReflect108 (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (v w : ι → k) (c : kˣ) :
    frameMatrix105 A B T *ᵥ v = (c : k) • (frameMatrix105 A B T *ᵥ w) ↔
    v = (c : k) • w := by
  constructor
  · intro h
    have e := congrArg (fun z : ι → k => frameMatrix105 B A T.symm *ᵥ z) h
    change frameMatrix105 B A T.symm *ᵥ (frameMatrix105 A B T *ᵥ v) =
      frameMatrix105 B A T.symm *ᵥ ((c : k) • (frameMatrix105 A B T *ᵥ w)) at e
    rw [Matrix.mulVec_smul, frameVectorBack108, frameVectorBack108] at e
    exact e
  · intro h
    rw [h, Matrix.mulVec_smul]
end Cartier473
