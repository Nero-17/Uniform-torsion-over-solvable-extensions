import Mathlib

namespace Q473Plus.Cad

theorem period26_relative_coatom {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    (N M : Subgroup Δ) (oM : IsOpen (M : Set Δ)) (lt : M < N)
    (mx : ∀ L : Subgroup Δ, M ≤ L → L < N → L ≤ M) :
    IsOpen (M.subgroupOf N : Set N) ∧ IsCoatom (M.subgroupOf N) := by
  refine ⟨oM.preimage (continuous_subtype_val : Continuous (Subtype.val : N → Δ)), ?_, ?_⟩
  · intro h
    apply lt.not_ge
    intro x hx
    change (⟨x, hx⟩ : N) ∈ M.subgroupOf N
    rw [h]
    exact Subgroup.mem_top _
  · intro L hL
    by_contra hn
    have hmap : L.map N.subtype < N := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, _, rfl⟩
        exact x.property
      · intro h
        apply hn
        apply top_unique
        intro x _
        obtain ⟨y, hy, he⟩ := h x.property
        have e : y = x := Subtype.ext he
        exact e ▸ hy
    have hM : M ≤ L.map N.subtype := by
      intro x hx
      exact ⟨⟨x, lt.le hx⟩, hL.le (show (⟨x, lt.le hx⟩ : N) ∈ M.subgroupOf N from hx), rfl⟩
    apply hL.not_ge
    intro x hx
    exact mx _ hM hmap (show N.subtype x ∈ L.map N.subtype from ⟨x, hx, rfl⟩)

end Q473Plus.Cad
