import Legendre473TranslatedCubicField
namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical
noncomputable section
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

def infinityDen97 {A : Type} [CommRing A] (u v w z : A) : A :=
  let c := (3*u)^2 + (3*u)*(3*w) + (3*w)^2 - 4*(3*u+3*w) + 3
  c * (c^2 + (4-3*u-3*w)*(-3*v + -3*z)^2)

variable {A K : Type} [CommRing A] [Field K] [Algebra ℚ K] [CharZero K]

theorem infinityOpenHit97 (φ : A →+* K) (u v w z : A)
    (hu : φ u = 0) (hv : φ v = 0) (hw : φ w = 0) (hz : φ z = 0) :
    infinityDen97 u v w z ∉ RingHom.ker φ := by
  rw [RingHom.mem_ker]
  norm_num [map_ofNat, infinityDen97,hu,hv,hw,hz]

theorem infinityOpenValue97 (φ : A →+* K) (u v w z : A)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (ho : infinityDen97 u v w z ∉ RingHom.ker φ) :
    ∃ (hh : (φ v)^2 = φ u*(1-φ u)*(1-3*φ u))
      (kk : (φ z)^2 = φ w*(1-φ w)*(1-3*φ w)) (r : Chart true →ₐ[ℚ] K),
      pointEquiv K ((fieldPointEquiv K).symm (fieldChart r)) =
        pointEquiv K (reciprocalInfinityInput (φ u) (φ v) hh) +
        pointEquiv K (reciprocalInfinityInput (φ w) (φ z) kk) := by
  have hh : (φ v)^2 = φ u*(1-φ u)*(1-3*φ u) := by
    simpa [map_ofNat] using congrArg φ h
  have kk : (φ z)^2 = φ w*(1-φ w)*(1-3*φ w) := by
    simpa [map_ofNat] using congrArg φ k
  refine ⟨hh,kk,translatedCubicField _ _ _ _ hh kk ?_⟩
  rw [isUnit_iff_ne_zero]
  rw [RingHom.mem_ker] at ho
  simpa [map_ofNat, infinityDen97, translatedCubicPrincipal, translatedInfinityFinite] using ho

end
end Q473.Legendre473
