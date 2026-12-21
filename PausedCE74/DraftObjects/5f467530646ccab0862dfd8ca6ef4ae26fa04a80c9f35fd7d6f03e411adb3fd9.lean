import InputDense
import InputPrime

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem spectrum_charts_avoid_components {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i)))
    {X : Scheme.{0}} [NoetherianSpace X] (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1)
    (e : ∀ i, ↥((U i).1) ≃ₜ PrimeSpectrum (R i ⧸ J i))
    (H : X.IdealSheafData)
    (support : ∀ i (x : ↥((U i).1)), x.val ∈ (H.support : Set X) ↔
      Ideal.Quotient.mk (J i) (h i) ∈ (e i x).asIdeal) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  refine input_dense_avoids (fun i => (U i).1) cover H ?_
  intro i
  apply (input_affine_chart_dense J h hc U e i).mono
  intro x hx
  exact fun hmem => hx ((support i x).mp hmem)

end Cartier473

