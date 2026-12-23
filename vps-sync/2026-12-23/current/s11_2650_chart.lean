import Mathlib

namespace Q473

theorem s11_2650_chart {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Zero E] (N H : Subgroup G)
    (closed : IsClosed (N : Set G)) (D LN LH : Set E) (_hD : 0 ∈ D)
    (exp : E → G) (U : Set G) (op : IsOpen U) (unit : 1 ∈ U)
    (chart : (N : Set G) ∩ U ⊆ exp '' (D ∩ LN))
    (inside : exp '' (D ∩ LH) ⊆ (H : Set G)) :
    ∃ W : Set G, IsOpen W ∧ (H : Set G) ⊆ W ∧
      (∀ x ∈ (N : Set G) ∩ W, ∃ h ∈ H, ∃ v ∈ D ∩ LN, x = h * exp v) ∧
      (∀ h ∈ H, ∀ v ∈ D ∩ LH, h * exp v ∈ H) ∧
      (LN ⊆ LH → D ∩ LN ⊆ D ∩ LH) ∧
      (LN ⊆ LH → (N : Set G) ∩ W ⊆ (H : Set G)) := by
  let W := (N : Set G)ᶜ ∪ ⋃ h : ↥(N ⊓ H), (fun x : G => (h : G)⁻¹ * x) ⁻¹' U
  have decomp : ∀ x ∈ (N : Set G) ∩ W, ∃ h ∈ H, ∃ v ∈ D ∩ LN, x = h * exp v := by
    rintro x ⟨hn, hw⟩
    have hu₀ : x ∈ ⋃ h : ↥(N ⊓ H), (fun z : G => (h : G)⁻¹ * z) ⁻¹' U :=
      Or.resolve_left hw (fun hnot => hnot hn)
    obtain ⟨h, hu⟩ := Set.mem_iUnion.mp hu₀
    have hm : (h : G)⁻¹ * x ∈ N := N.mul_mem (N.inv_mem h.property.1) hn
    obtain ⟨v, hv, he⟩ := chart ⟨hm, hu⟩
    refine ⟨h.val, h.property.2, v, hv, ?_⟩
    rw [he, mul_inv_cancel_left]
  have stay : ∀ h ∈ H, ∀ v ∈ D ∩ LH, h * exp v ∈ H :=
    fun _ hh v hv => H.mul_mem hh (inside ⟨v, hv, rfl⟩)
  refine ⟨W, closed.isOpen_compl.union (isOpen_iUnion fun h =>
    op.preimage (continuous_const.mul continuous_id)), ?_, decomp, stay, ?_, ?_⟩
  · intro x hx
    by_cases hn : x ∈ N
    · right
      apply Set.mem_iUnion.mpr
      refine ⟨⟨x, hn, hx⟩, ?_⟩
      change x⁻¹ * x ∈ U
      rwa [inv_mul_cancel]
    · exact Or.inl hn
  · exact fun sub _ hv => ⟨hv.1, sub hv.2⟩
  · intro sub x hx
    obtain ⟨h, hh, v, hv, rfl⟩ := decomp x hx
    exact stay h hh v ⟨hv.1, sub hv.2⟩

end Q473
