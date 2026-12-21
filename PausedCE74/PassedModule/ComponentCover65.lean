import Mathlib.Topology.NoetherianSpace
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace
theorem componentCover65 (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    ∃ S : Finset (Set X), (↑S : Set (Set X)) = irreducibleComponents X ∧
      (∀ x : X, ∃ C ∈ S, x ∈ C) ∧
      (∀ C ∈ S, IsIrreducible C ∧ IsClosed C) ∧
      (IsEmpty X → S = ∅) := by
  classical
  have hf : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_, ?_, ?_⟩
  · intro x
    exact ⟨irreducibleComponent x, hf.mem_toFinset.mpr
      (irreducibleComponent_mem_irreducibleComponents x), mem_irreducibleComponent⟩
  · intro C hC
    have hc := hf.mem_toFinset.mp hC
    exact ⟨hc.1, isClosed_of_mem_irreducibleComponents C hc⟩
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨x, _⟩ := (hf.mem_toFinset.mp hC).1.nonempty
    exact h.false x
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
