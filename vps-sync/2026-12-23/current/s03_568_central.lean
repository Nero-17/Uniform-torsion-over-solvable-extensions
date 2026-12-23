import Mathlib

namespace Q473.CE74.Central568

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (B : LinearMap.BilinForm K V)

private theorem transvection_iterate (alt : B.IsAlt) (v x : V) (n : ℕ) :
    (fun y : V => y + B y v • v)^[n] x = x + ((n : K) * B x v) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [B.add_left, B.smul_left, alt.self_eq_zero, mul_zero, add_zero,
      Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]

theorem central (alt : B.IsAlt) (nd : B.Nondegenerate) (F : Module.End K V)
    (comm : ∀ v : V, ∃ m : ℕ, 0 < m ∧
      Function.Commute F ((fun x : V => x + B x v • v)^[m])) :
    ∃ c : K, ∀ x : V, F x = c • x := by
  have rel (x v : V) : B x v • F v = B (F x) v • v := by
    obtain ⟨m, hm, h⟩ := comm v
    have h' := h x
    rw [transvection_iterate B alt, transvection_iterate B alt, map_add, map_smul,
      mul_smul, mul_smul] at h'
    have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have he := congrArg (fun z : V => (m : K)⁻¹ • z) (add_left_cancel h')
    simpa only [inv_smul_smul₀ hn] using he
  by_cases h : ∃ u : V, u ≠ 0
  · obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw⟩ : ∃ w : V, B w u ≠ 0 := by
      by_contra! hall
      exact hu (nd.2 u hall)
    let c := (B w u)⁻¹ * B (F w) u
    have hFu : F u = c • u := by
      have he := congrArg (fun z : V => (B w u)⁻¹ • z) (rel w u)
      simpa only [inv_smul_smul₀ hw, c, mul_smul] using he
    have paired (v : V) (hv : B u v ≠ 0) : F v = c • v := by
      have he := rel u v
      rw [hFu, B.smul_left, mul_comm c, mul_smul] at he
      have hc := congrArg (fun z : V => (B u v)⁻¹ • z) he
      simpa only [inv_smul_smul₀ hv] using hc
    have hwu : B u w ≠ 0 := by
      rw [← alt.neg_eq w u]
      exact neg_ne_zero.mpr hw
    refine ⟨c, fun x => ?_⟩
    by_cases hx : B u x = 0
    · have hsum := paired (x + w) (by rw [map_add, hx, zero_add]; exact hwu)
      rw [map_add, paired w hwu, smul_add] at hsum
      exact add_right_cancel hsum
    · exact paired x hx
  · refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Classical.byContradiction fun hn => h ⟨x, hn⟩
    rw [hx, map_zero, smul_zero]

end Q473.CE74.Central568
