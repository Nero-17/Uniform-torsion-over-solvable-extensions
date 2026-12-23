import Mathlib

namespace Q473.CE74.BoundaryAvoidance

variable {k E ι : Type*} [Field k] [AddCommGroup E] [Module k E]
    {K : ι → Type*} [∀ i, Field (K i)]
    {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Nontrivial (L i)]
    [∀ i, Module k (L i)] [∀ i, Module (K i) (L i)]
    (ev : ∀ i, E →ₗ[k] L i)
    (generated : ∀ i, Submodule.span (K i) (Set.range (ev i)) = ⊤)

include generated in
theorem proper (i : ι) : LinearMap.ker (ev i) ≠ ⊤ := by
  intro h
  have hz : Submodule.span (K i) (Set.range (ev i)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    have hk : s ∈ LinearMap.ker (ev i) := by rw [h]; trivial
    rw [LinearMap.mem_ker.mp hk]
    exact Submodule.zero_mem _
  rw [generated i] at hz
  exact top_ne_bot (le_antisymm hz bot_le)

include generated in
theorem simultaneous [Infinite k] [Finite ι] : ∃ s : E, ∀ i, ev i s ≠ 0 := by
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => LinearMap.ker (ev i)) (proper (K := K) ev generated)
  exact ⟨s, fun i h => hs i (LinearMap.mem_ker.mpr h)⟩

end Q473.CE74.BoundaryAvoidance

#print axioms Q473.CE74.BoundaryAvoidance.simultaneous