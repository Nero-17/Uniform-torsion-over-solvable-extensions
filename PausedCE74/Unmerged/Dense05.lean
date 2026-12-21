import GermDense04
import GermLocal04

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem dense05_avoids_of_colon {X : Scheme.{0}} [NoetherianSpace X]
    (H : X.IdealSheafData) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1)
    {R : ι → Type*} [∀ i, CommRing (R i)]
    (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (e : ∀ i, (R i ⧸ J i) ≃+* Γ(X, (U i).1))
    (eq : ∀ i, H.ideal (U i) = Ideal.span {e i (Ideal.Quotient.mk (J i) (h i))})
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i))) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  refine germ_dense04_avoids H U cover ?_
  intro i
  exact ⟨e i (Ideal.Quotient.mk (J i) (h i)), eq i,
    germ_local04 (J i) (h i) (e i) (hc i)⟩

end Cartier473
