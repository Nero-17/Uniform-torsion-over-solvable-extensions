import Q473Plus.Exact.TransposeOpen
import s02_324_padic_span
import s02_324_pair_b

namespace Q473Plus.Exact
open Set Module Matrix
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
set_option maxHeartbeats 1200000

theorem exact_lattice324 (W D : Submodule ℚ_[p] (N → ℚ_[p]))
    (splitV : IsCompl W D)
    (fixed : ∀ x, x ∈ W ↔ ∀ r ∈ residualGroup H, transposeDual H r x = x)
    {I : Type*} (S : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (sumD : D = ⨆ i, S i)
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (S i)) :
    let B := differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n)
    B = Submodule.span ℤ_[p] {z | ∃ i : residualGroup H, ∃ x ∈ Lat,
      transposeDual H i.val x - x = z} ∧
    B ≤ D.restrictScalars ℤ_[p] ∧
    IsOpen {x : D | x.val ∈ B} ∧ IsCompact {x : D | x.val ∈ B} ∧
    (D = ⊥ → B = ⊥) := by
  intro B
  let a := fun i : residualGroup H => transposeDual H i.val
  have eq : B = Submodule.span ℤ_[p] {z | ∃ i : residualGroup H, ∃ x ∈ Lat,
      a i x - x = z} := by
    unfold B
    rw [← residual_set]
    apply le_antisymm
    · apply (differencesOn_le _ _ _ _).mpr
      intro g hg x hx
      apply Submodule.subset_span
      refine ⟨⟨g⁻¹, (residualGroup H).inv_mem hg⟩, x, hx, ?_⟩
      change rationalTranspose H (g⁻¹)⁻¹ x - x = _
      rw [inv_inv]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, x, hx, rfl⟩
      exact (differencesOn_le (rationalTranspose H) Lat _ (residualGroup H)).mp
        le_rfl i.val⁻¹ ((residualGroup H).inv_mem i.property) x hx
  have stable : ∀ i x, x ∈ Lat → a i x ∈ Lat := by
    rintro i _ ⟨y, rfl⟩
    let g : Subgroup.derivedSeries H 0 := ⟨i.val⁻¹, by simp⟩
    exact ⟨integralTranspose H 0 g y, transpose_integral H 0 g y⟩
  have c : Continuous (integralInclusion (p := p) (ι := N)) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have cp : IsCompact (Lat : Set (N → ℚ_[p])) := isCompact_range c
  have spanD := Q473.PadicDifference324.difference_span (transposeDual H)
    (residualGroup H) W D splitV fixed S sumD
    (fun i g x hx => (simple i).2.1 g trivial ⟨x, hx, rfl⟩)
    (by
      intro i T hT hstable
      by_cases h : T = ⊥
      · exact Or.inl h
      · refine Or.inr (le_antisymm hT ((simple i).2.2 T hT h ?_))
        rintro g _ _ ⟨x, hx, rfl⟩
        exact hstable g x hx)
  obtain ⟨leD, op, compact⟩ := Q473.Difference324.full a Lat
    (open_of_span Lat integral_full) cp stable D spanD
  refine ⟨eq, ?_⟩
  rw [eq]
  refine ⟨leD, op, compact, ?_⟩
  intro h
  apply le_bot_iff.mp
  intro x hx
  have mem : x ∈ D := leD hx
  rw [h] at mem
  have hx0 : x = 0 := by simpa using mem
  rw [hx0]
  exact Submodule.zero_mem _

end Q473Plus.Exact
