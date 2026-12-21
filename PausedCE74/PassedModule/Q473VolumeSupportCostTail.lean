import Q473VolumeSupportMarkedCost
open Module Filter Topology
namespace Q473Plus.Cad

theorem volumeSupportCostTail {I : Type} (marked : Finset I)
    (e d : I → ℕ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (n : ℕ) (q : ℕ → ℝ)
    {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    (V : ℕ → ↥marked → ℕ → Type)
    [∀ k i j, AddCommGroup (V k i j)] [∀ k i j, Module ℂ (V k i j)]
    [∀ k i j, FiniteDimensional ℂ (V k i j)]
    (res : ∀ k (i : ↥marked), A k →ₗ[ℂ] V k i (e i.val))
    (C D : ↥marked → ℕ → ℝ) (empty : ∀ k i, finrank ℂ (V k i 0) = 0)
    (layer : ∀ i : ↥marked, ∀ j < e i.val, ∀ᶠ k in atTop,
      (finrank ℂ (V k i (j+1)) : ℝ) - finrank ℂ (V k i j) ≤
      (d i.val : ℝ) * q k + ((d i.val : ℝ) * C i j + D i j) * (m k : ℝ) ^ n)
    (W : ℕ → ℕ → Type) [∀ k j, AddCommGroup (W k j)] [∀ k j, Module ℂ (W k j)]
    [∀ k j, FiniteDimensional ℂ (W k j)]
    (step : ∀ᶠ k in atTop, ∀ j < m k,
      ∃ restrict : W k j →ₗ[ℂ] LinearMap.range (LinearMap.pi (res k)),
        Nonempty ((LinearMap.ker restrict) ≃ₗ[ℂ] W k (j+1)))
    {L t : ℝ} (hq : Tendsto (fun k => q k / (m k : ℝ)^(n+1)) atTop (𝓝 L))
    (ht : ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * L < t) :
    ∀ᶠ k in atTop, ((finrank ℂ (W k 0) - finrank ℂ (W k (m k)) : ℕ) : ℝ) /
      (m k : ℝ)^(n+2) < t := by
  classical
  let mass : ℝ := ((∑ i ∈ marked, e i * d i : ℕ) : ℝ)
  let error : ℝ := ∑ i : ↥marked, ∑ j ∈ Finset.range (e i.val),
    ((d i.val : ℝ) * C i j + D i j)
  have together : ∀ᶠ k in atTop, ∀ i : ↥marked, ∀ j : Fin (e i.val),
      (finrank ℂ (V k i (j.val+1)) : ℝ) - finrank ℂ (V k i j.val) ≤
      (d i.val : ℝ) * q k + ((d i.val : ℝ) * C i j.val + D i j.val) * (m k : ℝ)^n :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => layer i j.val j.isLt
  have hm' : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have herr : Tendsto (fun k => error / (m k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm'
  have lim : Tendsto (fun k => mass * (q k / (m k : ℝ)^(n+1)) + error / (m k : ℝ))
      atTop (𝓝 (mass * L)) := by
    simpa only [add_zero] using (hq.const_mul mass).add herr
  filter_upwards [step, together, hm.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds ht)] with k hs hl hp hu
  have hmpos : (0 : ℝ) < m k := by exact_mod_cast hp
  have cost := volumeSupportMarkedCost marked e d (m k) n (q k) (V k) (res k) C D
    (empty k) (fun i j hj => hl i ⟨j,hj⟩) (W k) hs
  refine lt_of_le_of_lt ?_ hu
  refine le_trans (div_le_div_of_nonneg_right cost (by positivity)) ?_
  change (m k : ℝ) * (mass * q k + error * (m k : ℝ)^n) / (m k : ℝ)^(n+2) ≤
    mass * (q k / (m k : ℝ)^(n+1)) + error / (m k : ℝ)
  apply le_of_eq
  rw [pow_add, pow_succ]
  field_simp
  <;> ring
#print axioms volumeSupportCostTail
end Q473Plus.Cad
