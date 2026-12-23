import Mathlib

namespace Q473.CE74.FrameKer2727

open Filter Topology

variable {E F G U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem frame_ker (x : E) (f : E → F) (g : E → G) (u : F → U) (v : G → V)
    (A : U ≃L[ℂ] V)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (hu : DifferentiableAt ℂ u (f x)) (hv : DifferentiableAt ℂ v (g x))
    (iu : Function.Injective (fderiv ℂ u (f x)))
    (iv : Function.Injective (fderiv ℂ v (g x)))
    (he : v ∘ g =ᶠ[𝓝 x] A ∘ (u ∘ f)) :
    LinearMap.ker (fderiv ℂ g x).toLinearMap =
      LinearMap.ker (fderiv ℂ f x).toLinearMap := by
  have hd : fderiv ℂ (v ∘ g) x = fderiv ℂ (A ∘ (u ∘ f)) x :=
    he.fderiv_eq
  rw [fderiv_comp x hv hg, A.comp_fderiv, fderiv_comp x hu hf] at hd
  ext w
  change fderiv ℂ g x w = 0 ↔ fderiv ℂ f x w = 0
  have hw : fderiv ℂ v (g x) (fderiv ℂ g x w) =
      A (fderiv ℂ u (f x) (fderiv ℂ f x w)) :=
    DFunLike.congr_fun hd w
  constructor
  · intro h
    apply iu
    apply A.injective
    simp only [← hw, h, map_zero]
  · intro h
    apply iv
    simp only [hw, h, map_zero]

end Q473.CE74.FrameKer2727
