import Q473VolumeRestrictedOrder
import Vol473Extension
open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_restricted_ray_local_order
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I J : Type} [Finite I] [Fintype J]
    (U : I → Z.Opens) [∀ j, Nonempty (U j)] [∀ j, Algebra ℂ Γ(Z, U j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (U j)
      (algebraMap ℂ Γ(Z, U j) c) = algebraMap ℂ Z.functionField c)
    (w : I → Z.functionFieldˣ) (m : ℕ) (x : J → ∀ j, Γ(Z, U j))
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (generic : A →ₗ[ℂ] Z.functionField) (chart : ∀ j, A →ₗ[ℂ] Γ(Z, U j))
    (matching : ∀ t j, genericSection Z U w j (hZ j) (chart j t) = generic t)
    {T : Type*} (rep : T → A) (ht : ∀ t, generic (rep t) ∈ markedCoefficientSpace Z U hZ w m x)
    {R : Type*} [CommRing R] (j : I) (φ : Γ(Z, U j) →+* R)
    (z : R) (e : ℕ) {N : ℕ} (coord : Fin N → R) (v : Fin N → ℕ)
    (orders : ∀ q, z ^ (e * v q) ∣ coord q)
    (ε s : ℝ) (finite : Prop) (hε : 0 < ε) (he : 0 < e) (hs : 0 < s)
    (f : T → R) (b : ℕ)
    (base : (m : ℝ) * (ε * e * ((∑ q, v q : ℕ) : ℝ) +
      (if finite ∧ ε * ((∑ q, v q : ℕ) : ℝ) < 1 then (e : ℝ) / s else 0)) ≤ b)
    (pull : ∀ t, z ^ b * φ (chart j (rep t)) ∣ f t)
    (branch : ε * ((∑ q, v q : ℕ) : ℝ) < 1 →
      (if finite then (e : ℝ) < s else ε * e * ((∑ q, v q : ℕ) : ℝ) < 1) →
      ∃ i, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x i j)) :
    vol473LocalOrder z f m := by
  let marked : Prop := ∃ i, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x i j)
  refine Or.inr ⟨ε, e, s, ((∑ q, v q : ℕ) : ℝ), finite, marked, hε, ?_, hs,
    Nat.cast_nonneg _, branch, ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt he
  intro t
  by_cases h : marked
  · have hd := volume_restricted_coordinate_order Z U hZ w m x generic chart matching
      (rep t) (ht t) j φ z e coord v orders h
    refine ⟨b + e * m, ?_, ?_⟩
    · rw [pow_add]
      exact dvd_trans (mul_dvd_mul_left _ hd) (pull t)
    · rw [if_pos h, mul_add, Nat.cast_add, Nat.cast_mul, mul_comm (e : ℝ) (m : ℝ)]
      exact add_le_add base le_rfl
  · refine ⟨b, dvd_trans (dvd_mul_right _ _) (pull t), ?_⟩
    rw [if_neg h, add_zero]
    exact base

end Q473Plus.Cad
