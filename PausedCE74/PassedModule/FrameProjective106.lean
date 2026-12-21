import FrameMatrix105
open scoped Matrix
namespace Cartier473
theorem frameProjective106 {k U V ι : Type*} [Field k] [Fintype ι]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (ev : V →ₗ[k] k) (hne : ev ≠ 0) (c : kˣ) :
    (fun i => (c : k) * ev (T (A i))) ≠ 0 ∧
    frameMatrix105 A B T *ᵥ (fun j => ev (B j)) ≠ 0 ∧
    ∀ i j : ι, ((c : k) * ev (T (A i))) *
        (frameMatrix105 A B T *ᵥ (fun l => ev (B l))) j =
      ((c : k) * ev (T (A j))) *
        (frameMatrix105 A B T *ᵥ (fun l => ev (B l))) i := by
  have hn : frameMatrix105 A B T *ᵥ (fun j => ev (B j)) ≠ 0 := by
    intro hz
    have h := frameRoundTrip105 A B T ev
    rw [hz, Matrix.mulVec_zero] at h
    apply hne
    apply B.ext
    intro i
    exact congrFun h.symm i
  refine ⟨?_, hn, ?_⟩
  · rw [frameChange105] at hn
    exact smul_ne_zero c.ne_zero hn
  · intro i j
    rw [frameChange105]
    ring
end Cartier473
