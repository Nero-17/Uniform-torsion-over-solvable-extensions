import Mathlib

namespace Q473.S11Orbit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def orbit (U : Subgroup G) (δ : G) : Set G :=
  {x | ∃ u ∈ U, u⁻¹ * δ * u = x}

def generated (U : Subgroup G) (δ : G) : Subgroup G :=
  (Subgroup.closure (orbit U δ)).topologicalClosure

lemma stable (U : Subgroup G) (δ u : G) (hu : u ∈ U) :
    generated U δ ≤ (generated U δ).comap (MulAut.conj u).toMonoidHom := by
  unfold generated
  refine Subgroup.topologicalClosure_minimal _ ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x ⟨v,hv,rfl⟩
    change u * (v⁻¹ * δ * v) * u⁻¹ ∈ (Subgroup.closure (orbit U δ)).topologicalClosure
    apply (Subgroup.closure (orbit U δ)).le_topologicalClosure
    apply Subgroup.subset_closure
    exact ⟨v * u⁻¹, U.mul_mem hv (U.inv_mem hu), by group⟩
  · change IsClosed ((fun x : G => u * x * u⁻¹) ⁻¹'
      (↑(Subgroup.closure (orbit U δ)).topologicalClosure : Set G))
    exact (Subgroup.closure (orbit U δ)).isClosed_topologicalClosure.preimage
      (by fun_prop)

theorem construct (H : Subgroup G) (hH : IsClosed (H : Set G))
    (basis : ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
      ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ W)
    (γ : G) (V : Set G) (ho : IsOpen V) (hne : V.Nonempty)
    (h : ∀ g ∈ V, g⁻¹ * γ * g ∈ H) :
    ∃ g ∈ V, ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      generated U (g⁻¹ * γ * g) ≤ H ∧
      ∀ u ∈ U, ∀ x : G, x ∈ generated U (g⁻¹ * γ * g) ↔
        u * x * u⁻¹ ∈ generated U (g⁻¹ * γ * g) := by
  obtain ⟨g,hg⟩ := hne
  obtain ⟨U,hu,hs⟩ := basis ((fun x : G => g * x) ⁻¹' V)
    (ho.preimage (by fun_prop)) (by simpa using hg)
  refine ⟨g,hg,U,hu,?_,?_⟩
  · unfold generated
    refine Subgroup.topologicalClosure_minimal _ ?_ hH
    rw [Subgroup.closure_le]
    rintro x ⟨v,hv,rfl⟩
    have hv' : g * v ∈ V := hs hv
    rw [show v⁻¹ * (g⁻¹ * γ * g) * v = (g * v)⁻¹ * γ * (g * v) by group]
    exact h (g * v) hv'
  · intro u hU x
    constructor
    · exact fun hx => stable U _ u hU hx
    · intro hx
      have t : u⁻¹ * (u * x * u⁻¹) * (u⁻¹)⁻¹ ∈ generated U (g⁻¹ * γ * g) :=
        stable U _ u⁻¹ (U.inv_mem hU) hx
      simpa [mul_assoc] using t

end Q473.S11Orbit
