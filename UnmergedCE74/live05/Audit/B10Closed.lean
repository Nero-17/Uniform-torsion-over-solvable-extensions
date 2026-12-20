import Mathlib.Topology.Maps.Basic

namespace Q473Plus.Audit

theorem b10_open_of_closed_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (g : X → Y)
    (closed : IsClosedMap g) (bij : Function.Bijective g) : IsOpenMap g := by
  intro U hU
  have h : g '' Uᶜ = (g '' U)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
      exact hx (bij.1 he ▸ hz)
    · intro hy
      obtain ⟨x, rfl⟩ := bij.2 y
      exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
  have hc := closed Uᶜ hU.isClosed_compl
  rw [h] at hc
  exact isClosed_compl_iff.mp hc

#print axioms b10_open_of_closed_bijective
end Q473Plus.Audit

