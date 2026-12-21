import RealDense

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem input_dense_of_charts {X : Scheme.{0}} {ι : Type*}
    (U : ι → X.Opens) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (D : Set X) (hd : ∀ i, Dense ((Subtype.val : ↥(U i) → X) ⁻¹' D)) :
    Dense D := by
  intro x
  rw [mem_closure_iff]
  intro V hv hx
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨y, hy, hD⟩ := (hd i).inter_open_nonempty
    ((Subtype.val : ↥(U i) → X) ⁻¹' V)
    (hv.preimage continuous_subtype_val) ⟨⟨x, hi⟩, hx⟩
  exact ⟨y.val, hy, hD⟩

theorem input_dense_avoids {X : Scheme.{0}} [NoetherianSpace X] {ι : Type*}
    (U : ι → X.Opens) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (H : X.IdealSheafData)
    (hd : ∀ i, Dense ((Subtype.val : ↥(U i) → X) ⁻¹' ((H.support : Set X)ᶜ))) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) :=
  real_dense_avoids NoetherianSpace.finite_irreducibleComponents H
    (input_dense_of_charts U cover _ hd)

end Cartier473
