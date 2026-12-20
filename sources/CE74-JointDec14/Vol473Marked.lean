import Vol473Factors

namespace Q473Plus.Cad

theorem vol473Marked {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (z : R) (I : Ideal A) (e m : ℕ)
    (h : ∀ x ∈ I, z ^ e ∣ φ x) (y : A) (hy : y ∈ I ^ m) :
    z ^ (m * e) ∣ φ y := by
  have hle : I.map φ ≤ Ideal.span ({z ^ e} : Set R) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_span_singleton.mpr (h x hx)
  have hm : φ y ∈ (I.map φ) ^ m := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ hy
  have hs : φ y ∈ (Ideal.span ({z ^ e} : Set R)) ^ m :=
    (pow_le_pow_left' hle m) hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul,
    Nat.mul_comm e m] at hs
  exact hs

end Q473Plus.Cad
