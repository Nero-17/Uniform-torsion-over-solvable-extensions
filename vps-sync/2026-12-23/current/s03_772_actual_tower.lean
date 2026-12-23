import Q473Plus.Surface.PrescribedOdd
import s03_772_depth
import s03_772_reduce

namespace Q473Plus.Surface.Actual772
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open scoped Topology
open Reduce772
noncomputable section

local instance compactFour (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

variable {p : ℕ} [Fact p.Prime] (U : Subgroup (fourFactor p))

def A : U →* (M ℤ_[p])ˣ :=
  (standardFour ℤ_[p]).subtype.comp ((evalFour p).toMonoidHom.comp U.subtype)

abbrev π (n : ℕ) := (red (A U) n).rangeRestrict

theorem actual_tower (_odd : Odd p) (op : IsOpen (U : Set (fourFactor p)))
    (pro : ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (q : U →* G), Continuous q → Function.Surjective q → IsPGroup p G) :
    Topology.IsInducing (fun x : U => (A U x).val) ∧
    (∀ V ∈ 𝓝 (1 : U), ∃ n, ((π U n).ker : Set U) ⊆ V) ∧
    ProPrimeTower p U := by
  let W : OpenSubgroup (fourFactor p) := ⟨U, op⟩
  letI : CompactSpace U := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  have ce : Continuous (evalFour p) :=
    continuous_apply (⟨inferInstance⟩ : PLift (Fact p.Prime))
  have ca : Continuous (fun x : U => (A U x).val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp (ce.comp continuous_subtype_val))
  have inj : Function.Injective (fun x : U => (A U x).val) := by
    intro x y h
    apply Subtype.ext
    apply (evalFour p).injective
    apply Subtype.ext
    exact Units.ext h
  have ind := (ca.isClosedEmbedding inj).isEmbedding.isInducing
  have rr := reduction (A U) (fun i j => ca.matrix_elem i j)
  have key (n : ℕ) (x : U) : x ∈ (π U n).ker ↔ ∀ i j,
      (p : ℤ_[p]) ^ n ∣ ((A U x).val i j - (1 : M ℤ_[p]) i j) := by
    rw [(rr n).2.2.2 x]
    have one := ((rr n).2.2.2 1).mp (π U n).ker.one_mem
    rw [map_one, Units.val_one] at one
    simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero, one]
  have cofinal : ∀ V ∈ 𝓝 (1 : U), ∃ n, ((π U n).ker : Set U) ⊆ V := by
    intro V hv
    obtain ⟨n,hn⟩ := Q473.CE74.Depth772.uniform_depth p _ ind
      (by simp) V hv
    refine ⟨n, fun x hx => hn x ?_⟩
    intro i j
    have hd := (key n x).mp hx i j
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hd
    exact hd
  refine ⟨ind, cofinal, fun n => ↥(red (A U) n).range, fun _ => inferInstance,
    π U, fun n => (rr n).1, ?_, ?_, ?_, ?_⟩
  · intro n
    letI : Finite (red (A U) n).range := (rr n).1
    letI : TopologicalSpace (red (A U) n).range := ⊥
    letI : DiscreteTopology (red (A U) n).range := ⟨rfl⟩
    exact pro _ (π U n) (rr n).2.2.1 (rr n).2.1
  · intro n
    letI : TopologicalSpace (red (A U) n).range := ⊥
    letI : DiscreteTopology (red (A U) n).range := ⟨rfl⟩
    exact (isClosed_singleton (x := (1 : (red (A U) n).range))).preimage
      (show Continuous (π U n) from (rr n).2.2.1)
  · intro m n h x hx
    exact (key m x).mpr fun i j =>
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) h) ((key n x).mp hx i j)
  · intro x hx
    by_contra h
    obtain ⟨n,hn⟩ := cofinal ({x}ᶜ : Set U)
      (isClosed_singleton.isOpen_compl.mem_nhds (show (1 : U) ≠ x from Ne.symm h))
    exact (hn (show x ∈ (π U n).ker from MonoidHom.mem_ker.mpr (hx n))) rfl

end
end Q473Plus.Surface.Actual772
#print axioms Q473Plus.Surface.Actual772.actual_tower
