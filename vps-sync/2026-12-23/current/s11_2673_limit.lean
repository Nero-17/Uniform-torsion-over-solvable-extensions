import Mathlib

open Filter MeasureTheory Set
open scoped Topology Pointwise

namespace Q473.FixedSheets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem product_open (H U : Subgroup G) (ho : IsOpen (U : Set G)) :
    IsOpen ((H : Set G) * (U : Set G)) := by
  have eq : (H : Set G) * (U : Set G) =
      ⋃ h : H, (fun x : G => (h : G)⁻¹ * x) ⁻¹' (U : Set G) := by
    ext x
    constructor
    · rintro ⟨h, hh, u, hu, rfl⟩
      exact mem_iUnion.mpr ⟨⟨h, hh⟩, by simpa using hu⟩
    · intro hx
      obtain ⟨h, hu⟩ := mem_iUnion.mp hx
      exact ⟨h, h.property, (h : G)⁻¹ * x, hu, mul_inv_cancel_left _ _⟩
  rw [eq]
  exact isOpen_iUnion fun h => ho.preimage (continuous_const.mul continuous_id)

theorem fixed_limit [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (H : Subgroup G)
    (hc : IsClosed (H : Set G)) (U : ℕ → Subgroup G)
    (ho : ∀ j, IsOpen (U j : Set G)) (hd : Antitone U)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ j, (U j : Set G) ⊆ V) (γ : G) :
    Tendsto (fun j => μ {g : G | g⁻¹ * γ * g ∈ (H : Set G) * (U j : Set G)})
      atTop (𝓝 (μ {g : G | g⁻¹ * γ * g ∈ H})) := by
  let f : G → G := fun g => g⁻¹ * γ * g
  let A := fun j => f ⁻¹' ((H : Set G) * (U j : Set G))
  have cf : Continuous f := (continuous_id.inv.mul continuous_const).mul continuous_id
  have hm : ∀ j, MeasurableSet (A j) :=
    fun j => ((product_open H (U j) (ho j)).preimage cf).measurableSet
  have dec : Antitone A := by
    intro i j hij g hg
    obtain ⟨h, hh, u, hu, eq⟩ := hg
    exact ⟨h, hh, u, hd hij hu, eq⟩
  have inter : (⋂ j, A j) = f ⁻¹' (H : Set G) := by
    ext g
    rw [mem_iInter]
    constructor
    · intro hg
      change f g ∈ (H : Set G)
      by_contra hn
      have ct : Continuous (fun u : G => f g * u⁻¹) :=
        continuous_const.mul continuous_id.inv
      have nb : (fun u : G => f g * u⁻¹) ⁻¹' (H : Set G)ᶜ ∈ 𝓝 (1 : G) :=
        (hc.isOpen_compl.preimage ct).mem_nhds (by simpa using hn)
      obtain ⟨j, hj⟩ := hb _ nb
      obtain ⟨h, hh, u, hu, eq⟩ := hg j
      have out : f g * u⁻¹ ∉ (H : Set G) := hj hu
      apply out
      rw [← eq, mul_inv_cancel_right]
      exact hh
    · intro hg j
      exact ⟨f g, hg, 1, (U j).one_mem, mul_one _⟩
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun j => (hm j).nullMeasurableSet) dec ⟨0, measure_ne_top μ (A 0)⟩
  rw [inter] at lim
  exact lim

end Q473.FixedSheets
