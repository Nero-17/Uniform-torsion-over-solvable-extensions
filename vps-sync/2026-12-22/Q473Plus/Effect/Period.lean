import Q473Plus.Effect.CadGeoCheck
open Set Filter
namespace Q473Plus.Cad
theorem finite_targets_of_period_cover
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]
    {Y : Type*} (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (dominates : Subgroup G → Y → Prop)
    (pull : ∀ L M : Subgroup G, L ≤ M → ∀ y, dominates M y → dominates L y)
    (dim : Y → ℕ) (volume : Y → ℝ) (generalType : Y → Prop)
    (big : ∀ y, 0 < volume y → generalType y)
    (constantPeriod : Subgroup G → Prop)
    (tower : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ n : ℕ, (n = 0 → constantPeriod H) ∧ ¬ constantPeriod H ∧
      ∃ factor : ℝ, 0 < factor ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
        ∃ y, dominates ((H.map (π j)).comap (π j)) y ∧ dim y = n ∧
          ∃ degree : ℕ, (((H.map (π j)).comap (π j)).index : ℝ) = factor * degree ∧ c * degree ≤ volume y) :
    ∃ (b : ℕ) (s : Set Y), s.Finite ∧ (∀ y ∈ s, 0 < dim y ∧ generalType y) ∧
      ∀ L : Subgroup G, IsClosed (L : Set G) → b < L.index → ∃ y ∈ s, dominates L y := by

  apply finite_targets_of_volume π hf isolated dominates pull dim volume generalType big
  intro H hH hI
  obtain ⟨n, hz, hnc, factor, hfpos, c, hc, ht⟩ := tower H hH hI
  refine ⟨n, Nat.pos_of_ne_zero (fun h => hnc (hz h)), c / factor, div_pos hc hfpos, ?_⟩
  filter_upwards [ht] with j hj
  obtain ⟨y, hd, he, degree, hdeg, hv⟩ := hj
  refine ⟨y, hd, he, ?_⟩
  rw [hdeg, ← mul_assoc, div_mul_cancel₀ _ hfpos.ne']
  exact hv

#print axioms finite_targets_of_period_cover
end Q473Plus.Cad
