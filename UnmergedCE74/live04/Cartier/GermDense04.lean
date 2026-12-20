import ActualPrime
import InputDense

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem germ_dense04_chart {X : Scheme.{0}} (H : X.IdealSheafData)
    (U : X.affineOpens) (s : Γ(X, U.1)) (eq : H.ideal U = Ideal.span {s})
    (hs : Function.Injective (fun t => s * t)) :
    Dense ((Subtype.val : ↥(U.1) → X) ⁻¹' ((H.support : Set X)ᶜ)) := by
  have he : ((Subtype.val : ↥(U.1) → X) ⁻¹' ((H.support : Set X)ᶜ)) =
      {x : ↥(U.1) | x.val ∈ X.basicOpen s} := by
    ext x
    change x.val ∉ H.support ↔ x.val ∈ X.basicOpen s
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) x.property, eq,
      X.zeroLocus_span, X.zeroLocus_singleton]
    exact not_not
  rw [he]
  exact actual_affine_basic_dense U s hs

theorem germ_dense04_avoids {X : Scheme.{0}} [NoetherianSpace X]
    (H : X.IdealSheafData) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1)
    (charts : ∀ i, ∃ s : Γ(X, (U i).1), H.ideal (U i) = Ideal.span {s} ∧
      Function.Injective (fun t => s * t)) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  refine input_dense_avoids (fun i => (U i).1) cover H ?_
  intro i
  obtain ⟨s, eq, hs⟩ := charts i
  exact germ_dense04_chart H (U i) s eq hs

end Cartier473
