import Mathlib
open MeasureTheory Filter Set
open scoped Topology Pointwise Classical
namespace Q473.Tail2673

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable def ratio (γ : G) (K : Subgroup G) [Fintype (G ⧸ K)] : ℝ :=
  ((Finset.univ.filter (fun x : G ⧸ K => γ • x = x)).card : ℝ) /
    Fintype.card (G ⧸ K)

theorem tail_mass (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (U : ℕ → Subgroup G)
    [∀ j, (U j).Normal] (ho : ∀ j, IsOpen (U j : Set G)) (hd : Antitone U)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ j, (U j : Set G) ⊆ V) (γ : G) (b : ℕ)
    (fixed_mass : ∀ (K : Subgroup G), IsOpen (K : Set G) → ∀ [Fintype (G ⧸ K)],
      (μ {g : G | g⁻¹ * γ * g ∈ K}).toReal = ratio γ K)
    (fixed_limit : IsClosed (H : Set G) → (∀ j, IsOpen (U j : Set G)) →
      Antitone U → (∀ V ∈ 𝓝 (1 : G), ∃ j, (U j : Set G) ⊆ V) →
      Tendsto (fun j => μ {g : G | g⁻¹ * γ * g ∈ (H : Set G) * (U j : Set G)})
        atTop (𝓝 (μ {g : G | g⁻¹ * γ * g ∈ H}))) :
    ∃ K : ℕ → Subgroup G, (∀ j, K j = H ⊔ U (b+j)) ∧
      (∀ j, (K j : Set G) = (H : Set G) * (U (b+j) : Set G)) ∧
      (∀ j, IsOpen (K j : Set G)) ∧ (∀ j, Finite (G ⧸ K j)) ∧
      ∃ ft : ∀ j, Fintype (G ⧸ K j),
        Tendsto (fun j => @ratio G _ γ (K j) (ft j)) atTop
          (𝓝 (μ {g : G | g⁻¹ * γ * g ∈ H}).toReal) := by
  let K := fun j => H ⊔ U (b+j)
  have prod (j : ℕ) : (K j : Set G) = (H : Set G) * (U (b+j) : Set G) := by
    ext x
    exact Subgroup.mem_sup_of_normal_right
  have op (j : ℕ) : IsOpen (K j : Set G) := by
    rw [prod]
    have e : (H : Set G) * (U (b+j) : Set G) =
        ⋃ h : H, (fun x : G => (h : G)⁻¹ * x) ⁻¹' (U (b+j) : Set G) := by
      ext x
      constructor
      · rintro ⟨h, hh, u, hu, rfl⟩
        exact mem_iUnion.mpr ⟨⟨h, hh⟩, by simpa using hu⟩
      · intro hx
        obtain ⟨h, hu⟩ := mem_iUnion.mp hx
        exact ⟨h, h.property, (h : G)⁻¹ * x, hu, mul_inv_cancel_left _ _⟩
    rw [e]
    exact isOpen_iUnion fun h => (ho (b+j)).preimage (continuous_const.mul continuous_id)
  have fin (j : ℕ) : Finite (G ⧸ K j) := (K j).quotient_finite_of_isOpen (op j)
  let ft : ∀ j, Fintype (G ⧸ K j) := fun j => @Fintype.ofFinite _ (fin j)
  refine ⟨K, fun _ => rfl, prod, op, fin, ft, ?_⟩
  have ht : Tendsto (fun j : ℕ => b+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j b) tendsto_id
  have hl := (ENNReal.tendsto_toReal (measure_ne_top μ {g : G | g⁻¹ * γ * g ∈ H})).comp
    ((fixed_limit hc ho hd hb).comp ht)
  apply hl.congr'
  filter_upwards with j
  have e := @fixed_mass (K j) (op j) (ft j)
  change (μ {g : G | g⁻¹ * γ * g ∈ (K j : Set G)}).toReal = _ at e
  rw [prod j] at e
  exact e

end Q473.Tail2673
