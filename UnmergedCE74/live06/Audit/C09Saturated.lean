import Mathlib.Topology.Maps.Basic

namespace Q473Plus.Audit

theorem c09_open_image_of_saturated {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (g : X → Y)
    (closed : IsClosedMap g) (onto : Function.Surjective g)
    {U : Set X} (hU : IsOpen U)
    (sat : ∀ x z, g z = g x → z ∈ U → x ∈ U) : IsOpen (g '' U) := by
  have h : g '' Uᶜ = (g '' U)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
      exact hx (sat x z he hz)
    · intro hy
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
  have hc := closed Uᶜ hU.isClosed_compl
  rw [h] at hc
  exact isClosed_compl_iff.mp hc

#print axioms c09_open_image_of_saturated
end Q473Plus.Audit
