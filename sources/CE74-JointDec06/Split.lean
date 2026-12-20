import Mathlib

namespace Q473Plus.Lie.Nearby

/-- The order-span of any finite full family gives a stable full lattice. -/
theorem order_stable_full_lattice (O A K : Type*) [CommRing O] [Ring A] [Field K]
    [Algebra O A] [Module.Finite O A]
    {V : Type*} [AddCommGroup V] [Module O V] [Module A V] [Module K V]
    [IsScalarTower O A V] {s : Set V} (hs : s.Finite)
    (full : Submodule.span K s = ⊤) :
    ∃ M : Submodule O V, Module.Finite O M ∧
      Submodule.span K (M : Set V) = ⊤ ∧ ∀ a : A, ∀ v ∈ M, a • v ∈ M := by
  let N := Submodule.span A s
  have hN : N.FG := Submodule.fg_span hs
  letI : Module.Finite A N := Module.Finite.iff_fg.mpr hN
  refine ⟨N.restrictScalars O, ?_, ?_, fun a v hv => N.smul_mem a hv⟩
  · change Module.Finite O N
    exact Module.Finite.trans A N
  · apply top_unique
    rw [← full]
    exact Submodule.span_mono (show s ⊆ (N : Set V) from Submodule.subset_span)

end Q473Plus.Lie.Nearby
