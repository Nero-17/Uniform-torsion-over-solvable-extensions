import Q473Plus.Exact.OpenSpan
import Q473Plus.Exact.Restriction

namespace Q473Plus.Exact
open Module

variable {p : ℕ} [Fact p.Prime] {V G : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

/-- Integral differences span each simple summand moved by the normal
subgroup. No integral splitting of the ambient lattice is required. -/
theorem simple_le_integral_differences_324
    (ρ : G →* Module.End ℚ_[p] V) (R : Subgroup G) [normal : R.Normal]
    (L : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (L : Set V) = ⊤)
    (W : Submodule ℚ_[p] V) (simple : simpleUnder ρ ⊤ W)
    (moved : ∃ r ∈ R, ∃ x ∈ W, ρ r x ≠ x) :
    W ≤ Submodule.span ℚ_[p] ((Submodule.span ℤ_[p]
      {y : V | ∃ r ∈ R, ∃ x ∈ L, ρ r x - x = y}) : Set V) := by
  let S : Set V := {y | ∃ r ∈ R, ∃ x : V, ρ r x - x = y}
  let U := Submodule.span ℚ_[p] S
  have stable : stableUnder ρ ⊤ U := by
    intro g _
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, x, rfl⟩
    change ρ g (ρ r x - x) ∈ U
    rw [map_sub]
    apply Submodule.subset_span
    refine ⟨g * r * g⁻¹, normal.conj_mem r hr g, ρ g x, ?_⟩
    rw [← mul_apply_eq_comp (ρ (g * r * g⁻¹)) (ρ g), ← map_mul,
      mul_assoc (g * r) g⁻¹ g, inv_mul_cancel, mul_one,
      ← mul_apply_eq_comp (ρ g) (ρ r), ← map_mul]
  have inside : W ≤ W ⊓ U := by
    apply simple.2.2 _ inf_le_left
    · obtain ⟨r, hr, x, hx, ne⟩ := moved
      have mem : ρ r x - x ∈ W ⊓ U :=
        ⟨W.sub_mem (simple.2.1 r (by trivial) ⟨x, hx, rfl⟩) hx,
          Submodule.subset_span ⟨r, hr, x, rfl⟩⟩
      intro e
      rw [e, Submodule.mem_bot] at mem
      exact ne (sub_eq_zero.mp mem)
    · intro g hg
      exact le_inf ((Submodule.map_mono inf_le_left).trans (simple.2.1 g hg))
        ((Submodule.map_mono inf_le_right).trans (stable g hg))
  refine (inside.trans inf_le_right).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨r, hr, x, rfl⟩
  obtain ⟨n, hn⟩ := clearLattice L x (by rw [full]; trivial)
  let N := Submodule.span ℤ_[p] {y : V | ∃ r ∈ R, ∃ x ∈ L, ρ r x - x = y}
  have mem : (p : ℚ_[p]) ^ n • (ρ r x - x) ∈ N := by
    apply Submodule.subset_span
    exact ⟨r, hr, _, hn, by rw [map_smul, smul_sub]⟩
  have h := (Submodule.span ℚ_[p] (N : Set V)).smul_mem
    ((p : ℚ_[p]) ^ n)⁻¹ (Submodule.subset_span mem)
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [inv_smul_smul₀ (pow_ne_zero n hp)] at h
  exact h

/-- The residual difference lattice spans the entire complement. -/
theorem residual_difference_span_324 {ι : Type*}
    (ρ : G →* Module.End ℚ_[p] V) (R : Subgroup G) [R.Normal]
    (L : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (L : Set V) = ⊤)
    (D : Submodule ℚ_[p] V) (W : ι → Submodule ℚ_[p] V)
    (decomp : D = ⨆ i, W i) (simple : ∀ i, simpleUnder ρ ⊤ (W i))
    (separate : ∀ x ∈ D, (∀ r ∈ R, ρ r x = x) → x = 0)
    (split : ∀ x : V, ∃ y ∈ D, ∀ r ∈ R, ρ r (x - y) = x - y) :
    Submodule.span ℚ_[p] ((Submodule.span ℤ_[p]
      {y : V | ∃ r ∈ R, ∃ x ∈ L, ρ r x - x = y}) : Set V) = D := by
  classical
  have incl (i : ι) : W i ≤ D := by rw [decomp]; exact le_iSup W i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    have stable : stableUnder ρ ⊤ D := by
      intro g hg
      apply Submodule.map_le_iff_le_comap.mpr
      conv_lhs => rw [decomp]
      exact iSup_le fun i => Submodule.map_le_iff_le_comap.mp
        (((simple i).2.1 g hg).trans (incl i))
    have sub : Submodule.span ℤ_[p] {y : V | ∃ r ∈ R, ∃ x ∈ L, ρ r x - x = y}
        ≤ D.restrictScalars ℤ_[p] := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, x, _, rfl⟩
      obtain ⟨y, hy, fix⟩ := split x
      have e := fix r hr
      rw [map_sub] at e
      have eq : ρ r x - x = ρ r y - y := by
        rw [sub_eq_iff_eq_add] at e
        rw [e]
        abel
      rw [eq]
      exact D.sub_mem (stable r (by trivial) ⟨y, hy, rfl⟩) hy
    exact fun _ hx => sub hx
  · rw [decomp]
    apply iSup_le
    intro i
    apply simple_le_integral_differences_324 ρ R L full (W i) (simple i)
    by_contra no
    apply (simple i).1
    apply eq_bot_iff.mpr
    intro x hx
    apply Submodule.mem_bot.mpr
    apply separate x (incl i hx)
    intro r hr
    by_contra ne
    exact no ⟨r, hr, x, hx, ne⟩

end Q473Plus.Exact
