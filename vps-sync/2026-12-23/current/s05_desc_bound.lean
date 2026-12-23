import Mathlib

namespace Q473.Descent1395

theorem length_bound {I : Type} [Finite I]
    (Q : QuadraticForm ℝ (I → ℝ)) (hQ : Q.PosDef)
    (c : ℝ) :
    ∃ B : ℤ, ∀ v : I → ℤ, Q (fun i => (v i : ℝ)) = c → ∀ i, |v i| ≤ B := by
  classical
  letI := Fintype.ofFinite I
  have hc : Continuous Q := by
    have h : Continuous (fun x => Q.polarBilin x x) :=
      Q.polarBilin.toContinuousBilinearMap.continuous.clm_apply continuous_id
    have he : (fun x => Q x) = (fun x => Q.polarBilin x x / 2) := by
      funext x
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul]
      ring
    change Continuous (fun x => Q x)
    rw [he]
    exact h.div_const 2
  let S := Metric.sphere (0 : I → ℝ) 1
  have unit : ∀ x : I → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ S := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hs : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn hs hc.continuousOn
    have hu0 : u ≠ 0 := by
      intro he
      simp [S, he] at hu
    have hp : 0 < Q u := hQ u hu0
    obtain ⟨B, hB⟩ := exists_int_gt (Real.sqrt (c / Q u))
    refine ⟨B, ?_⟩
    intro v hv i
    let x : I → ℝ := fun j => (v j : ℝ)
    have hxB : ‖x‖ ≤ Real.sqrt (c / Q u) := by
      by_cases hx : x = 0
      · simpa [hx] using Real.sqrt_nonneg (c / Q u)
      have hm : Q u ≤ Q (‖x‖⁻¹ • x) := hmin (unit x hx)
      have he : Q x = c := hv
      rw [Q.map_smul, smul_eq_mul, he, ← sq, inv_pow, ← div_eq_inv_mul] at hm
      have hd := (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mp hm
      have hl : ‖x‖ ^ 2 ≤ c / Q u := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hd)
      exact (Real.sqrt_sq (norm_nonneg x)).symm.le.trans (Real.sqrt_le_sqrt hl)
    have hi : |(v i : ℝ)| ≤ (B : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans (hxB.trans hB.le)
    exact_mod_cast hi
  · refine ⟨0, ?_⟩
    intro v _ i
    let x : I → ℝ := fun j => (v j : ℝ)
    have hx : x = 0 := by
      by_contra hn
      exact hs ⟨_, unit x hn⟩
    have hi : (v i : ℝ) = 0 := congrFun hx i
    have hz : v i = 0 := by exact_mod_cast hi
    simp [hz]

end Q473.Descent1395
