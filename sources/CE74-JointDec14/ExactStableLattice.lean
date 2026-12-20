import Q473Plus.Exact.ResidualSolvable

namespace Q473Plus.Exact
open Module Filter Topology

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (a : G →* Module.End ℚ_[p] V)
    (L : Submodule ℤ_[p] V) (st : ∀ g x, x ∈ L → a g x ∈ L)

theorem residual_solvable_iff_fix_all [CompactSpace G]
    (ca : Continuous fun z : G × V => a z.1 z.2)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V)) :
    Group.IsSolvable (G ⧸ latticeKernel a L 1 st) ↔
      ∀ g ∈ residualCore G, ∀ x : V, a g x = x := by
  rw [← residual_solvable a L st ca op cp]
  constructor
  · intro fix g hg x
    apply fix g hg x
    have lim : Tendsto (fun n : ℕ => (p : ℚ_[p])^n • x) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul (tendsto_const_nhds (x := x))
    obtain ⟨n, hn⟩ := (lim.eventually (op.mem_nhds L.zero_mem)).exists
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have mem := (Submodule.span ℚ_[p] (L : Set V)).smul_mem
      ((p : ℚ_[p])^n)⁻¹ (Submodule.subset_span hn)
    rw [inv_smul_smul₀ (pow_ne_zero n hp)] at mem
    exact mem
  · exact fun fix g hg x _ => fix g hg x

theorem residual_solvable_lattice_independent [CompactSpace G]
    (M : Submodule ℤ_[p] V) (stable : ∀ g x, x ∈ M → a g x ∈ M)
    (ca : Continuous fun z : G × V => a z.1 z.2)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V))
    (opM : IsOpen (M : Set V)) (cpM : IsCompact (M : Set V)) :
    Group.IsSolvable (G ⧸ latticeKernel a L 1 st) ↔
      Group.IsSolvable (G ⧸ latticeKernel a M 1 stable) :=
  (residual_solvable_iff_fix_all a L st ca op cp).trans
    (residual_solvable_iff_fix_all a M stable ca opM cpM).symm

end Q473Plus.Exact
