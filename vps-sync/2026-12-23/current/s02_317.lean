import Q473Plus.Exact.ResidualSolvable
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Q473Plus.Exact.Factor317
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (a : G →* Module.End ℚ_[p] V) (L : Submodule ℤ_[p] V)
    (st : ∀ g x, x ∈ L → a g x ∈ L)

theorem criterion (ca : Continuous fun z : G × V => a z.1 z.2)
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

theorem dual :
    (∀ g ∈ residualCore G, ∀ x : V, a g x = x) ↔
    (∀ g ∈ residualCore G, ∀ φ : Module.Dual ℚ_[p] V, φ.comp (a g⁻¹) = φ) := by
  constructor
  · intro h g hg φ
    ext x
    exact congrArg φ (h _ ((residualCore G).inv_mem hg) x)
  · intro h g hg x
    apply Module.eval_apply_injective ℚ_[p]
    ext φ
    have eq := h g⁻¹ ((residualCore G).inv_mem hg) φ
    rw [inv_inv] at eq
    exact DFunLike.congr_fun eq x

variable (U : Submodule ℚ_[p] V) (stable : ∀ g x, x ∈ U → a g x ∈ U)

noncomputable def restricted (stable : ∀ g x, x ∈ U → a g x ∈ U) : G →* Module.End ℚ_[p] U where
  toFun g := (a g).restrict (stable g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change a 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change a (g * h) x.val = a g (a h x.val)
    rw [map_mul]; rfl

noncomputable def intersection : Submodule ℤ_[p] U :=
  L.comap (U.subtype.restrictScalars ℤ_[p])

include st in
theorem preserved (g : G) (x : U) (hx : x ∈ intersection L U) :
    restricted a U stable g x ∈ intersection L U :=
  st g x.val hx

theorem factor [FiniteDimensional ℚ_[p] V]
    (ca : Continuous fun z : G × V => a z.1 z.2)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V)) :
    Group.IsSolvable (G ⧸ latticeKernel (restricted a U stable) (intersection L U) 1
      (preserved a L st U stable)) ↔
    ∀ g ∈ residualCore G, ∀ φ : Module.Dual ℚ_[p] U,
      φ.comp (restricted a U stable g⁻¹) = φ := by
  apply Iff.trans _ (dual (restricted a U stable))
  apply criterion
  · exact (ca.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk
        (fun z => stable z.1 z.2.val z.2.property)
  · exact op.preimage continuous_subtype_val
  · exact U.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage cp

end Q473Plus.Exact.Factor317
#print axioms Q473Plus.Exact.Factor317.factor
#print axioms Q473Plus.Exact.Factor317.criterion
