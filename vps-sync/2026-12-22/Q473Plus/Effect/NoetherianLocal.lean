import Mathlib
namespace Q473Plus.Effect.RankTables.StandardChart
open Set TopologicalSpace
theorem noetherian_local (X : Type) [TopologicalSpace X] [NoetherianSpace X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro U hu x hx
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  let bad := {Z ∈ irreducibleComponents X | y ∉ Z}
  have fin : bad.Finite := NoetherianSpace.finite_irreducibleComponents.subset
    (fun _ h => h.1)
  have closed : IsClosed (⋃₀ bad) := by
    rw [sUnion_eq_biUnion]
    exact fin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  refine ⟨U ∩ (⋃₀ bad)ᶜ, ?_, hu.inter closed.isOpen_compl,
    connectedComponentIn_subset U x hy, ?_⟩
  · intro z hz
    have h : y ∈ irreducibleComponent z := by
      by_contra hn
      exact hz.2 (mem_sUnion_of_mem mem_irreducibleComponent
        (show irreducibleComponent z ∈ bad from ⟨irreducibleComponent_mem_irreducibleComponents z,hn⟩))
    have pre : IsPreconnected (irreducibleComponent z ∩ U) :=
      by
        apply IsPreirreducible.isPreconnected
        rintro V W hv hw ⟨a,⟨ha,hua⟩,hva⟩ ⟨b,⟨hb,hub⟩,hwb⟩
        obtain ⟨c,hc,⟨huc,hvc⟩,_,hwc⟩ :=
          (isIrreducible_irreducibleComponent (x := z)).2 (U ∩ V) (U ∩ W)
            (hu.inter hv) (hu.inter hw) ⟨a,ha,hua,hva⟩ ⟨b,hb,hub,hwb⟩
        exact ⟨c,⟨hc,huc⟩,hvc,hwc⟩
    rw [connectedComponentIn_eq hy]
    exact pre.subset_connectedComponentIn ⟨h,connectedComponentIn_subset U x hy⟩
      inter_subset_right ⟨mem_irreducibleComponent,hz.1⟩
  · rintro ⟨Z,hZ,h⟩
    exact hZ.2 h
end Q473Plus.Effect.RankTables.StandardChart
