import Mathlib

namespace Q473.CE74

/-- P is the compact projected image with its analytic topology, A the
positive-dimensional adjoint factor with its Zariski topology. The
zero-dimensional analytic image has open singletons. -/
theorem noMissingFactor2638 {I : Type*} (missing : I → Prop)
    (P A : I → Type*) [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T1Space (A i)] [∀ i, Infinite (A i)]
    (incl : ∀ i, P i → A i) (dense : ∀ i, DenseRange (incl i))
    (zeroDim : ∀ i, missing i → ∀ x : P i, IsOpen ({x} : Set (P i))) :
    ∀ i, ¬ missing i := by
  intro i hi
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : P i => ({x} : Set (P i))) (zeroDim i hi)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩)
  have hfin : (Set.univ : Set (P i)).Finite := by
    apply t.finite_toSet.subset
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hy', hxy⟩ := Set.mem_iUnion.mp hy
    exact (show x = y from hxy) ▸ hy'
  have hr : (Set.range (incl i)).Finite := by
    simpa using hfin.image (incl i)
  apply Set.infinite_univ (α := A i)
  apply hr.subset
  intro x _
  have hx : x ∈ closure (Set.range (incl i)) := dense i x
  rwa [hr.isClosed.closure_eq] at hx

end Q473.CE74

#print axioms Q473.CE74.noMissingFactor2638
