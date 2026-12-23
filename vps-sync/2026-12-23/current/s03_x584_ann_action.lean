import Mathlib

namespace Q473.S03.AnnAction

variable {K V T G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup T] [Group G]

/-- This works over any field, in particular over the level field ZMod p.
Only the image of L is needed, so reduction need not be surjective. -/
theorem recover (π : T →+ V) (L : AddSubgroup T) (hker : π.ker ≤ L)
    (U : Submodule K V) (himage : (U : Set V) = π '' (L : Set T))
    (ρ : G →* (V ≃ₗ[K] V))
    (hstable : ∀ g : G, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ H : Submodule K (Module.Dual K V),
      (∀ f, f ∈ H ↔ ∀ v ∈ U, f v = 0) ∧
      (∀ g : G, ∀ f ∈ H, f.comp (ρ g⁻¹).toLinearMap ∈ H) ∧
      (∀ x : T, x ∈ L ↔ ∀ f ∈ H, f (π x) = 0) := by
  refine ⟨U.dualAnnihilator, fun f => Submodule.mem_dualAnnihilator f, ?_, ?_⟩
  · intro g f hf
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (hstable g⁻¹ v hv)
  · intro x
    rw [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    change x ∈ L ↔ π x ∈ (U : Set V)
    rw [himage]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      have hxy : x - y ∈ π.ker := by
        change π (x - y) = 0
        rw [map_sub, he, sub_self]
      simpa only [sub_add_cancel] using L.add_mem (hker hxy) hy

end Q473.S03.AnnAction
