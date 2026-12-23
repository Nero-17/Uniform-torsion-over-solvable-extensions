import s08_2128_coordcomplete

namespace Q473.Homotopy2128.CurvLimit

open Filter Topology

variable {K I : Type*} [NormedField K] [Fintype I]

noncomputable def bracketCoord (c : I → I → I → K) (x y : I → K) (i : I) : K :=
  ∑ j, ∑ k, c i j k * x j * y k

def row (b : Fin 3 × I → K) (a : Fin 3) (i : I) : K := b (a,i)

noncomputable def curvature (c : I → I → I → K) (b : Fin 3 × I → K)
    (q : Fin 3 × I) : K :=
  if q.1 = 0 then bracketCoord c (row b 0) (row b 1) q.2 - b (2,q.2)
  else if q.1 = 1 then bracketCoord c (row b 1) (row b 2) q.2 - 2 * b (1,q.2)
  else bracketCoord c (row b 2) (row b 0) q.2 - 2 * b (0,q.2)

theorem continuous_curvature (c : I → I → I → K) : Continuous (curvature c) := by
  apply continuous_pi
  rintro ⟨a,i⟩
  fin_cases a <;> simp [curvature, bracketCoord, row] <;> fun_prop

theorem exact_limit [CompleteSpace K] {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1)
    (c : I → I → I → K) (s : ℕ) (u : ℕ → Fin 3 × I → K) (b : Fin 3 × I → K)
    (hu : ∀ k, ∃ N, ∀ n, N ≤ n → Coord ρ k (u n) b)
    (hr : ∀ n, Res ρ (curvature c) (10*s+n) (u n)) :
    curvature c b = 0 ∧
    (∀ i, bracketCoord c (row b 0) (row b 1) i = b (2,i)) ∧
    (∀ i, bracketCoord c (row b 1) (row b 2) i = 2 * b (1,i)) ∧
    (∀ i, bracketCoord c (row b 2) (row b 0) i = 2 * b (0,i)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h1
  have hb : Tendsto u atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := (hp.eventually (gt_mem_nhds hε)).exists
    obtain ⟨N,hN⟩ := hu k
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    exact (hN n hn i).trans_lt hk
  have hz : Tendsto (fun n => curvature c (u n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hp.eventually (gt_mem_nhds hε)] with n hn
    change dist (curvature c (u n) i) 0 < ε
    rw [dist_zero_right]
    exact (hr n i).trans_lt ((pow_le_pow_of_le_one hρ.le h1.le
      (show n ≤ 10*s+n by omega)).trans_lt hn)
  have he : curvature c b = 0 :=
    tendsto_nhds_unique (((continuous_curvature c).tendsto b).comp hb) hz
  refine ⟨he, ?_, ?_, ?_⟩
  · intro i
    simpa [curvature, sub_eq_zero] using congrFun he (0,i)
  · intro i
    simpa [curvature, sub_eq_zero] using congrFun he (1,i)
  · intro i
    simpa [curvature, sub_eq_zero] using congrFun he (2,i)

end Q473.Homotopy2128.CurvLimit

#print axioms Q473.Homotopy2128.CurvLimit.exact_limit
