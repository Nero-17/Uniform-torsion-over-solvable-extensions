import Main10Next

namespace Q473Plus.Surface

/-- Nonfixed reduction makes the second coefficient a unit. The two
coordinate formulae are the images in the quadratic residue field. -/
theorem nonfixed_omega_unit {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (ι : (R ⧸ IsLocalRing.maximalIdeal R) →+* k)
    (σ : kˣ ≃* kˣ) (u : kˣ) (inv : σ u = u⁻¹)
    (q : ℕ) (hq : 2 ≤ q) (ord : orderOf u = 2 ^ q - 1)
    (h a : ℕ) (off : h % q ≠ a % q) (x ω : k) (b : R)
    (coords : ((u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ) : kˣ) : k) =
      x + ι (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) b) * ω)
    (conj : (σ (u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)) : k) =
      x - ι (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) b) * ω) :
    IsUnit b := by
  by_contra bad
  have mem : b ∈ IsLocalRing.maximalIdeal R := bad
  have zero : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) b = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr mem
  apply off
  apply (simultaneous_fixed_multiplier σ u inv q hq ord h a).mp
  apply Units.ext
  rw [conj, coords, zero, map_zero, zero_mul, sub_zero, add_zero]

/-- The actual two generators (1,0) and p^L (c,b) generate exactly
the pairs whose second coordinate belongs to p^L R when b is a unit. -/
theorem omega_generator_coordinates {R : Type*} [CommRing R]
    (p c b : R) (L : ℕ) (unit : IsUnit b) (x y : R) :
    (∃ s t : R, x = s + t * (p ^ L * c) ∧ y = t * (p ^ L * b)) ↔
      p ^ L ∣ y := by
  constructor
  · rintro ⟨s, t, _, rfl⟩
    exact ⟨t * b, by ring⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := unit
    refine ⟨x - (z * ↑v⁻¹) * (p ^ L * c), z * ↑v⁻¹, by ring, ?_⟩
    calc
      p ^ L * z = (p ^ L * z) * (↑v⁻¹ * (v : R)) := by simp
      _ = _ := by ring

end Q473Plus.Surface
