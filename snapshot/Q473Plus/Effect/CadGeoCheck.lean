import Q473Plus.Cad.Targets
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Set Filter
namespace Q473Plus.Cad

theorem finite_targets_of_volume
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
    (tower : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
        ∃ y, dominates ((H.map (π j)).comap (π j)) y ∧ dim y = n ∧
          c * (((H.map (π j)).comap (π j)).index : ℝ) ≤ volume y) :
    ∃ (b : ℕ) (s : Set Y), s.Finite ∧ (∀ y ∈ s, 0 < dim y ∧ generalType y) ∧
      ∀ L : Subgroup G, IsClosed (L : Set G) → b < L.index → ∃ y ∈ s, dominates L y := by
  let target := fun j (A : Subgroup (K j)) (y : Y) =>
    (0 < dim y ∧ generalType y) ∧ dominates (A.comap (π j)) y
  have ht : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      ∃ j y, target j (H.map (π j)) y := by
    intro H hH hI
    obtain ⟨n, hn, c, hc, eventual⟩ := tower H hH hI
    obtain ⟨j, y, hd, he, hv⟩ := eventual.exists
    refine ⟨j, y, ⟨he.symm ▸ hn, big y (lt_of_lt_of_le (mul_pos hc ?_) hv)⟩, hd⟩
    exact Nat.cast_pos.mpr Subgroup.index_pos
  obtain ⟨b, s, hs, h⟩ := finite_targets π hf target isolated ht
  refine ⟨b, s ∩ {y | 0 < dim y ∧ generalType y}, hs.inter_of_left _, fun _ hy => hy.2, ?_⟩
  intro L hL hi
  obtain ⟨y, hy, j, _, hgood, hd⟩ := h L hL hi
  exact ⟨y, ⟨hy, hgood⟩, pull L _ (Subgroup.le_comap_map _ _) y hd⟩

end Q473Plus.Cad
