import Mathlib

namespace Q473.Transline756

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (B : V →ₗ[K] V →ₗ[K] K) (F : V →ₗ[K] V)

def transvection (v x : V) := x + B x v • v

theorem iterate_formula (alt : ∀ v, B v v = 0) (v x : V) (n : ℕ) :
    (transvection B v)^[n] x = x + ((n : K) * B x v) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold transvection
    simp [map_add, map_smul, alt, add_mul, add_smul, add_assoc]

theorem scalar (alt : ∀ v, B v v = 0)
    (nd : ∀ v : V, v ≠ 0 → ∃ x, B x v ≠ 0)
    (comm : ∀ v : V, v ≠ 0 → ∃ n : ℕ, 0 < n ∧
      ∀ x, F ((transvection B v)^[n] x) = (transvection B v)^[n] (F x)) :
    ∃ c : K, F = c • LinearMap.id := by
  have relation (v x : V) (hb : B x v ≠ 0) :
      B x v • F v = B (F x) v • v := by
    have hv : v ≠ 0 := by
      intro h
      apply hb
      rw [h, map_zero]
    obtain ⟨n, hn, h⟩ := comm v hv
    have he := h x
    rw [iterate_formula B alt, iterate_formula B alt, map_add, map_smul,
        mul_smul, mul_smul] at he
    have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact smul_right_injective V hn' (add_left_cancel he)
  have line (v : V) (hv : v ≠ 0) : ∃ c : K, F v = c • v := by
    obtain ⟨x, hx⟩ := nd v hv
    refine ⟨(B x v)⁻¹ * B (F x) v, ?_⟩
    rw [mul_smul, ← relation v x hx, inv_smul_smul₀ hx]
  by_cases ex : ∃ v : V, v ≠ 0
  · obtain ⟨w, hw⟩ := ex
    obtain ⟨x, hx⟩ := nd w hw
    have hxn : x ≠ 0 := by
      intro he
      apply hx
      simp [he]
    obtain ⟨c, hc⟩ := line x hxn
    have off (v : V) (hv : B x v ≠ 0) : F v = c • v := by
      apply smul_right_injective V hv
      change B x v • F v = B x v • (c • v)
      rw [relation v x hv, hc, map_smul, LinearMap.smul_apply, smul_eq_mul,
          mul_comm c, mul_smul]
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro v
    change F v = c • v
    by_cases hv : B x v = 0
    · have h := off (v + w) (by rw [map_add, hv, zero_add]; exact hx)
      rw [map_add, smul_add, off w hx] at h
      exact add_right_cancel h
    · exact off v hv
  · refine ⟨0, ?_⟩
    apply LinearMap.ext
    intro v
    have hv : v = 0 := Classical.byContradiction fun h => ex ⟨v, h⟩
    simp [hv]

end Q473.Transline756
