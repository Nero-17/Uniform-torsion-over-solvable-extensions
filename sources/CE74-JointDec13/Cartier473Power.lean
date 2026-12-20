import Mathlib

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u v

/-- Extension along any ring map from an affine chart commutes with ideal
sheaf powers. In particular the map can be the germ at a point of the chart. -/
theorem cartier473_map_pow {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) {R : Type v} [CommRing R]
    (f : Γ(X, U) →+* R) (n : ℕ) :
    Ideal.map f ((I ^ n).ideal U) = (Ideal.map f (I.ideal U)) ^ n := by
  change Ideal.map f ((I.ideal U) ^ n) = _
  rw [Ideal.map_pow]

end AlgebraicGeometry.Scheme.IdealSheafData
