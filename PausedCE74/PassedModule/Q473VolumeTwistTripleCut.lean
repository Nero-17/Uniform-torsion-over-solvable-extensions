import Q473VolumeFixedDiscLayers
namespace Q473Plus.Cad

theorem volume_twist_triple_cut {R : Type*} [CommRing R] [IsDomain R]
    (w a b c : R) (hw : w ≠ 0) (e N m j : ℕ) (u v y z : Rˣ)
    (ab : a * (w ^ e) ^ j = b * ((v : R) * w ^ e) ^ j * (u : R) ^ m)
    (bc : b * ((v : R) * w ^ e) ^ j =
      c * ((z : R) * ((v : R) * w ^ e)) ^ j * (y : R) ^ m) :
    let q := Ideal.Quotient.mk (Ideal.span ({w ^ (e * N)} : Set R))
    q a = q c * q ((y : R) * (u : R)) ^ m * q ((z : R) * (v : R)) ^ j := by
  intro q
  apply volume_twist_cancel_before_reduction q (pow_ne_zero e hw) m j
  rw [ab, bc, mul_assoc (z : R) (v : R), mul_pow (y : R) (u : R)]
  ring

end Q473Plus.Cad
