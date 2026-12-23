import Mathlib

namespace Q473.PadicDifference324

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ_[p] V]

def Stable (ρ : Representation ℚ_[p] G V) (S : Submodule ℚ_[p] V) : Prop :=
  ∀ g : G, ∀ x ∈ S, ρ g x ∈ S

theorem difference_span (ρ : Representation ℚ_[p] G V) (R : Subgroup G) [R.Normal]
    (W D : Submodule ℚ_[p] V) (splitV : IsCompl W D)
    (fixed : ∀ x, x ∈ W ↔ ∀ r ∈ R, ρ r x = x)
    {ι : Type*} (S : ι → Submodule ℚ_[p] V) (sumD : D = ⨆ i, S i)
    (stableS : ∀ i, Stable ρ (S i))
    (simple : ∀ i, ∀ T : Submodule ℚ_[p] V, T ≤ S i → Stable ρ T →
      T = ⊥ ∨ T = S i) :
    D = Submodule.span ℚ_[p] {z | ∃ i : R, ∃ x : V, ρ i.val x - x = z} := by
  have stableD : Stable ρ D := by
    intro g
    have h : D ≤ D.comap (ρ g) := by
      rw [sumD]
      apply iSup_le
      intro i x hx
      exact (le_iSup S i : S i ≤ ⨆ j, S j) (stableS i g x hx)
    exact fun x hx => h hx
  symm
  have sets : {z | ∃ i : R, ∃ x : V, ρ i.val x - x = z} =
      {z | ∃ r ∈ R, ∃ x : V, ρ r x - x = z} := by
    ext z
    constructor
    · rintro ⟨i, x, hx⟩
      exact ⟨i.val, i.property, x, hx⟩
    · rintro ⟨r, hr, x, hx⟩
      exact ⟨⟨r, hr⟩, x, hx⟩
  rw [sets]
  let M := Submodule.span ℚ_[p] {z | ∃ r ∈ R, ∃ x : V, ρ r x - x = z}
  have diff (r : G) (hr : r ∈ R) (x : V) : ρ r x - x ∈ M :=
    Submodule.subset_span ⟨r, hr, x, rfl⟩
  have stableM : Stable ρ M := by
    intro g
    have h : M ≤ M.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, x, rfl⟩
      change ρ g (ρ r x - x) ∈ M
      rw [map_sub]
      have eq : ρ (g * r * g⁻¹) (ρ g x) = ρ g (ρ r x) := by
        calc
          _ = ρ (g * r * g⁻¹ * g) x := by rw [map_mul ρ (g * r * g⁻¹) g, mul_apply_eq_comp]
          _ = _ := by rw [mul_assoc (g * r), inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]
      rw [← eq]
      exact diff _ ((inferInstance : R.Normal).conj_mem r hr g) _
    exact fun x hx => h hx
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, x, rfl⟩
    have hx : x ∈ W ⊔ D := by rw [splitV.sup_eq_top]; trivial
    obtain ⟨w, hw, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (fixed w).mp hw r hr, add_sub_add_left_eq_sub]
    exact D.sub_mem (stableD r d hd) hd
  · change D ≤ M
    rw [sumD]
    apply iSup_le
    intro i
    have hs : S i ≤ D := by rw [sumD]; exact le_iSup S i
    have st : Stable ρ (S i ⊓ M) :=
      fun g x hx => ⟨stableS i g x hx.1, stableM g x hx.2⟩
    rcases simple i _ inf_le_left st with h | h
    · intro x hx
      have hw : x ∈ W := by
        apply (fixed x).mpr
        intro r hr
        have hm : ρ r x - x ∈ S i ⊓ M :=
          ⟨(S i).sub_mem (stableS i r x hx) hx, diff r hr x⟩
        rw [h, Submodule.mem_bot] at hm
        exact sub_eq_zero.mp hm
      have hz : x ∈ W ⊓ D := ⟨hw, hs hx⟩
      rw [splitV.inf_eq_bot, Submodule.mem_bot] at hz
      rw [hz]; exact M.zero_mem
    · exact le_of_eq_of_le h.symm inf_le_right

end Q473.PadicDifference324
