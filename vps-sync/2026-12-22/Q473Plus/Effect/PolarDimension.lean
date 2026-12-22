import Q473Plus.Effect.PolarReady
namespace Q473Plus.Geometry
theorem dimension_and_principal_of_hilbert_rr (N a b degree : ℕ) (chi : ℤ)
    (level : 0 < N)
    (hilbert : ∀ᶠ t : ℕ in Filter.atTop,
      ((2 : ℤ) * N * t)^b * chi = (2 * (N : ℤ) * t)^a)
    (rr : (degree : ℤ) = chi ^ 2) :
    b = a ∧ chi = 1 ∧ degree = 1 := by
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 hilbert
  let t := k+1
  have ht : 0 < t := Nat.succ_pos _
  have h := hk t (by unfold t; omega)
  have h' := hk (2*t) (by unfold t; omega)
  rw [Nat.cast_mul, Nat.cast_ofNat,
    show (2:ℤ)*N*(2*t) = 2*(2*N*t) by ring, mul_pow, mul_pow 2 (2*(N:ℤ)*t) a,
    mul_assoc, h] at h'
  have eq : (2:ℤ)^b = 2^a := mul_right_cancel₀ (by positivity : ((2:ℤ)*N*t)^a ≠ 0) h'
  have e : b = a := (pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective eq
  subst b
  exact ⟨rfl, principal_of_hilbert_rr N a degree chi level hilbert rr⟩
end Q473Plus.Geometry
