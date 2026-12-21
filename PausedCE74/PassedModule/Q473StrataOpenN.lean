import Mathlib.Topology.Constructions

namespace Q473.Strata

theorem avoidBadClosure {X B : Type*} [TopologicalSpace B]
    (p : X → B) (good : Set X) (η : B) (hη : η ∉ closure (p '' goodᶜ)) :
    ∃ V : Set B, IsOpen V ∧ η ∈ V ∧ p ⁻¹' V ⊆ good ∧
      ∀ W : Set B, IsOpen W → p ⁻¹' W ⊆ good → W ⊆ V := by
  refine ⟨(closure (p '' goodᶜ))ᶜ, isClosed_closure.isOpen_compl, hη, ?_, ?_⟩
  · intro x hx
    by_contra bad
    exact hx (subset_closure ⟨x, bad, rfl⟩)
  · intro W hopen inside b hb hcl
    have sub : p '' goodᶜ ⊆ Wᶜ := by
      rintro _ ⟨x, hx, rfl⟩ h
      exact hx (inside h)
    exact closure_minimal sub hopen.isClosed_compl hcl hb

end Q473.Strata

