import Mathlib

namespace Q473Plus.Cad

theorem volume_root_unit_descent {R k : Type*} [CommRing R] [CommRing k]
    (res : R →+* k) (σ : R →+* R) (m e : ℕ) (he : e ∣ m)
    (x t u χ : R) (v : Rˣ) (hx : x = u * t ^ m)
    (hu : σ u = u) (ht : σ t = χ * t) (hv : (v : R) ^ m = u)
    (residue : ∀ z, res (σ z) = res z)
    (unique : ∀ z : R, z ^ m = u → res z = res (v : R) → z = (v : R)) :
    σ (v : R) = (v : R) ∧
    σ ((v : R) * t) = χ * ((v : R) * t) ∧
    ((v : R) ^ (m / e)) ^ e = u ∧
    σ ((v : R) ^ (m / e)) = (v : R) ^ (m / e) ∧
    ((v : R) * t) ^ (m / e) = (v : R) ^ (m / e) * t ^ (m / e) ∧
    (((v : R) * t) ^ (m / e)) ^ e = x := by
  have fixed : σ (v : R) = (v : R) := by
    refine unique _ ?_ (residue _)
    rw [← map_pow, hv, hu]
  refine ⟨fixed, ?_, ?_, ?_, mul_pow _ _ _, ?_⟩
  · rw [map_mul, fixed, ht]
    ring
  · rw [← pow_mul, Nat.div_mul_cancel he, hv]
  · rw [map_pow, fixed]
  · rw [← pow_mul, Nat.div_mul_cancel he, mul_pow, hv, hx]

end Q473Plus.Cad
