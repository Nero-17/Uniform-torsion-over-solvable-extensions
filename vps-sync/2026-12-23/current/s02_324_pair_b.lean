import Mathlib

namespace Q473.Difference324
open Filter Topology Module

variable {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- The standard compact-open formulation of a full lattice.
Small scalars clear denominators simultaneously in a finite basis of D. -/
theorem full (a : ι → V →ₗ[ℚ_[p]] V) (L : Submodule ℤ_[p] V)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V))
    (stable : ∀ i x, x ∈ L → a i x ∈ L)
    (D : Submodule ℚ_[p] V)
    (spanD : D = Submodule.span ℚ_[p] {z | ∃ i x, a i x - x = z}) :
    let M := Submodule.span ℤ_[p] {z | ∃ i x, x ∈ L ∧ a i x - x = z}
    M ≤ D.restrictScalars ℤ_[p] ∧
    IsOpen {x : D | (x : V) ∈ M} ∧ IsCompact {x : D | (x : V) ∈ M} := by
  classical
  intro M
  have ml : M ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, hx, rfl⟩
    exact L.sub_mem (stable i x hx) hx
  have md : M ≤ D.restrictScalars ℤ_[p] := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, _, rfl⟩
    change a i x - x ∈ D
    rw [spanD]
    exact Submodule.subset_span ⟨i, x, rfl⟩
  let U : Submodule ℚ_[p] V := {
    carrier := {x | ∀ᶠ c : ℚ_[p] in 𝓝 0, c • x ∈ M}
    zero_mem' := Eventually.of_forall fun c => by simp
    add_mem' := by
      intro x y hx hy
      change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • x ∈ M at hx
      change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • y ∈ M at hy
      change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • (x + y) ∈ M
      filter_upwards [hx, hy] with c hc hd
      rw [smul_add]
      exact M.add_mem hc hd
    smul_mem' := by
      intro r x hx
      have ht : Tendsto (fun c : ℚ_[p] => c * r) (𝓝 0) (𝓝 0) := by
        simpa using (show Tendsto (fun c : ℚ_[p] => c) (𝓝 0) (𝓝 0) from tendsto_id).mul
          (tendsto_const_nhds (x := r))
      change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • x ∈ M at hx
      change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • (r • x) ∈ M
      filter_upwards [ht.eventually hx] with c hc
      rw [← mul_smul]
      exact hc }
  have du : D ≤ U := by
    rw [spanD]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, rfl⟩
    have ht : Tendsto (fun c : ℚ_[p] => c • x) (𝓝 0) (𝓝 0) := by
      simpa using ((show Continuous (fun c : ℚ_[p] => c • x) from
        continuous_id.smul continuous_const).continuousAt (x := 0)).tendsto
    change ∀ᶠ c : ℚ_[p] in 𝓝 0, c • (a i x - x) ∈ M
    filter_upwards [ht.eventually (op.mem_nhds L.zero_mem)] with c hc
    exact Submodule.subset_span ⟨i, c • x, hc, by rw [map_smul, smul_sub]⟩
  let b := Module.finBasis ℚ_[p] D
  have small (i : Fin (finrank ℚ_[p] D)) :
      ∀ᶠ x : D in 𝓝 0, (b.repr x i) • (b i : V) ∈ M := by
    have ht : Tendsto (b.coord i) (𝓝 0) (𝓝 0) := by
      simpa using ((b.coord i).continuous_of_finiteDimensional.continuousAt
        (x := 0)).tendsto
    have hi : ∀ᶠ c : ℚ_[p] in 𝓝 0, c • (b i : V) ∈ M := du (b i).property
    exact ht.eventually hi
  have nz : ∀ᶠ x : D in 𝓝 0, (x : V) ∈ M := by
    filter_upwards [eventually_all.mpr small] with x hx
    have e := congrArg D.subtype (b.sum_repr x)
    rw [map_sum] at e
    change D.subtype x ∈ M
    rw [← e]
    exact M.sum_mem fun i _ => hx i
  have near (x : D) : ∀ᶠ y : D in 𝓝 x, ((y : V) - (x : V)) ∈ M := by
    have ht : Tendsto (fun y : D => y - x) (𝓝 x) (𝓝 0) := by
      simpa using ((show Continuous (fun y : D => y - x) from continuous_id.sub continuous_const).continuousAt
        (x := x)).tendsto
    exact ht.eventually nz
  refine ⟨md, isOpen_iff_mem_nhds.mpr ?_, ?_⟩
  · intro x hx
    filter_upwards [near x] with y hy
    simpa using M.add_mem hy (show (x : V) ∈ M from hx)
  · have closed : IsClosed {x : D | (x : V) ∈ M} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [near x] with y hy
      intro h
      apply hx
      change (x : V) ∈ M
      simpa using M.sub_mem (show (y : V) ∈ M from h) hy
    exact (D.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
      cp).of_isClosed_subset closed (fun _ h => ml h)

end Q473.Difference324
