import Mathlib

namespace Q473Plus.Lattice678

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]

-- The primitive vector has a dual coordinate taking value one.
-- The range is P, so the injective parametrization identifies its
-- rescaled form with the original perfect pairing.
theorem symplectic_scale (B : M →ₗ[R] M →ₗ[R] R)
    (perfect : Function.Bijective B)
    (alt : ∀ x, B x x = 0) (w : M)
    (prim : ∃ f : M →ₗ[R] R, f w = 1)
    (p : R) (hp : p ≠ 0) (m : ℕ) :
    ∃ v : M, B w v = 1 ∧
      (∀ x : M, ∃ a b : R, ∃ z : M, B w z = 0 ∧ B v z = 0 ∧
        x = a • w + b • v + z) ∧
      ∃ D : M →ₗ[R] M, Function.Injective D ∧ D w = w ∧
        D v = p ^ (2*m) • v ∧
        (∀ z, B w z = 0 → B v z = 0 → D z = p ^ m • z) ∧
        (∀ y, y ∈ LinearMap.range D ↔ ∃ a : R, ∃ z q : M,
          B w z = 0 ∧ y = a • w + p ^ m • z + p ^ (2*m) • q) ∧
        (∀ x y, B (D x) (D y) = p ^ (2*m) * B x y) ∧
        0 + 2*m + m + m = 4*m := by
  have skew (x y : M) : B x y = -B y x := by
    have h := alt (x + y)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at h
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact h
  obtain ⟨f, hf⟩ := prim
  obtain ⟨u, hu⟩ := perfect.2 f
  let v := -u
  have hv : B w v = 1 := by rw [skew, show v = -u from rfl, map_neg, LinearMap.neg_apply, hu, hf, neg_neg]
  have hw : B v w = -1 := by rw [skew, hv]
  refine ⟨v, hv, ?_, ?_⟩
  · intro x
    refine ⟨-B v x, B w x, x - ((-B v x) • w + B w x • v), ?_, ?_, ?_⟩
    · simp [alt, hv]
    · simp [alt, hw]
    · abel
  let t := p ^ m
  have ht : p ^ (2*m) = t^2 := by rw [mul_comm, pow_mul]
  rw [ht]
  let D : M →ₗ[R] M := t • LinearMap.id +
    (t - 1) • (B v).smulRight w + (t^2 - t) • (B w).smulRight v
  have d (x : M) : D x = t • x + (t - 1) • (B v x • w) +
      (t^2 - t) • (B w x • v) := rfl
  have dw : D w = w := by rw [d, hw, alt]; module
  have dv : D v = t^2 • v := by rw [d, hv, alt]; module
  have scale (x y : M) : B (D x) (D y) = t^2 * B x y := by
    rw [d, d]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, alt, hv, hw, skew x w, skew x v]
    ring
  refine ⟨D, ?_, dw, dv, ?_, ?_, scale, by omega⟩
  · intro x y h
    apply perfect.1
    ext z
    apply mul_left_cancel₀ (show t^2 ≠ 0 from pow_ne_zero _ (pow_ne_zero _ hp))
    rw [← scale, ← scale, h]
  · intro z hz h'z
    simp [d, hz, h'z, t]
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(t - 1) * B v x, x - B w x • v, B w x • v, ?_, ?_⟩
      · simp [hv]
      · rw [d]; module
    · rintro ⟨a, z, q, hz, rfl⟩
      refine ⟨a • w + (z - ((t - 1) * B v z) • w) +
        (t • q - (t * (t - 1) * B v q) • w - (t - 1) • (B w q • v)), ?_⟩
      simp only [map_add, map_sub, map_smul, dw, dv, d z, d q, hz]
      module

end Q473Plus.Lattice678
