import Mathlib

namespace Q473.CE74.FiniteAlgebra2999

theorem canonical_topology (p : ℕ) [Fact p.Prime] (A : Type*) [Ring A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] :
    letI := moduleTopology ℤ_[p] A
    T2Space A ∧ IsTopologicalRing A ∧ ContinuousSMul ℤ_[p] A := by
  letI := moduleTopology ℤ_[p] A
  letI : IsModuleTopology ℤ_[p] A := ⟨rfl⟩
  letI : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℤ_[p] A
  refine ⟨?_, inferInstance, inferInstance⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] A
  have q := IsModuleTopology.isQuotientMap_of_surjective hf
  -- Noetherianity gives a second finite free presentation onto the kernel.
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' ℤ_[p] (LinearMap.ker f)
  let u := (LinearMap.ker f).subtype.comp g
  have hu : Continuous u := IsModuleTopology.continuous_of_linearMap u
  have eq : f ⁻¹' ({0} : Set A) = Set.range u := by
    ext x
    constructor
    · intro hx
      have hk : x ∈ LinearMap.ker f := LinearMap.mem_ker.mpr hx
      obtain ⟨y, hy⟩ := hg ⟨x, hk⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mp (g y).property
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  apply q.isCoinducing.isClosed_preimage.mp
  rw [eq]
  exact (isCompact_range hu).isClosed

end Q473.CE74.FiniteAlgebra2999
