import Mathlib

namespace Q473.Exception2881

/-- The topology on C is the Zariski topology. The two connected closures
are represented by subsets of the same ambient algebraic group. -/
theorem full_iff_open
    {K V W C Q Γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace C] [Group Γ] [TopologicalSpace Γ]
    (H : Subgroup Γ) (G X D : Submodule K V) (π : V →ₗ[K] W)
    (CX CG : Set C) (act : C → Q → Q) (br : V → V → V)
    (sub : X ≤ G) 
    (kernel : ∀ v ∈ G, π v = 0 → v ∈ D)
    (arith : G.map π ≤ X.map π)
    (perfect : D ≤ Submodule.span K {v | ∃ x ∈ D, ∃ y ∈ D, br x y = v})
    (ideal : CX = CG → ∀ x, ∀ y ∈ X, br x y ∈ X)
    (expDense : (∀ x, ∀ y ∈ X, br x y ∈ X) →
      ∃ U : Set C, CX ⊆ closure U ∧ ∀ g ∈ U, ∀ q, act g q = q)
    (closed : ∀ q, IsClosed {g | act g q = q})
    (differentiate : (∀ g ∈ CG, ∀ q, act g q = q) → ∀ x y, br x y ∈ X)
    (lieOpen : X = G → IsOpen (H : Set Γ))
    (compactIndex : IsOpen (H : Set Γ) → H.FiniteIndex)
    (finiteClosure : H.FiniteIndex → CX = CG) :
    CX = CG ↔ IsOpen (H : Set Γ) := by
  refine ⟨fun h => ?_, fun ho => finiteClosure (compactIndex ho)⟩
  obtain ⟨U, hd, hu⟩ := expDense (ideal h)
  have trivialAction : ∀ g ∈ CG, ∀ q, act g q = q := by
    intro g hg q
    have hs : U ⊆ {a | act a q = q} := fun a ha => hu a ha q
    exact closure_minimal hs (closed q) (hd (by rw [h]; exact hg))
  have derived : Submodule.span K {v | ∃ x ∈ D, ∃ y ∈ D, br x y = v} ≤ X := by
    apply Submodule.span_le.mpr
    rintro v ⟨x, _, y, _, rfl⟩
    exact differentiate trivialAction x y
  have dx := perfect.trans derived
  apply lieOpen
  refine le_antisymm sub ?_
  intro v hv
  obtain ⟨w, hw, he⟩ := arith (show π v ∈ G.map π from ⟨v, hv, rfl⟩)
  have hdif := kernel (v - w) (G.sub_mem hv (sub hw)) (by rw [map_sub, he, sub_self])
  have hsum := X.add_mem (dx hdif) hw
  rwa [sub_add_cancel] at hsum

end Q473.Exception2881
