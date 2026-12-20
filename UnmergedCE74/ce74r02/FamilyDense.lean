import Mathlib

open AlgebraicGeometry

namespace Cartier473

/-- On a fibre with disjoint components, finiteness makes each component open. -/
theorem family_dense_avoids {X : Scheme.{0}}
    (fin : (irreducibleComponents X).Finite)
    (unique : ∀ x : X, ∀ C E : Set X, C ∈ irreducibleComponents X → E ∈ irreducibleComponents X →
      x ∈ C → x ∈ E → C = E)
    (H : X.IdealSheafData) (hd : Dense ((H.support : Set X)ᶜ)) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  intro C hc sub
  let D := irreducibleComponents X \ {C}
  have closed : IsClosed (⋃₀ D) := by
    rw [Set.sUnion_eq_biUnion]
    exact fin.sdiff.isClosed_biUnion fun W hw =>
      isClosed_of_mem_irreducibleComponents W hw.1
  obtain ⟨x, hx⟩ := hc.1.nonempty
  have hx' : x ∈ (⋃₀ D)ᶜ := by
    rintro ⟨W, hw, hxw⟩
    exact hw.2 (show W = C from unique x W C hw.1 hc hxw hx)
  obtain ⟨y, hy, hn⟩ := hd.inter_open_nonempty _ closed.isOpen_compl ⟨x, hx'⟩
  apply hn
  apply sub
  by_contra h
  apply hy
  refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
    mem_irreducibleComponent⟩
  intro he
  change irreducibleComponent y = C at he
  exact h (he ▸ (show y ∈ irreducibleComponent y from mem_irreducibleComponent))

end Cartier473
