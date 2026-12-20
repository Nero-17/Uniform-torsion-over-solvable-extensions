import GermDense04
import GermLocal04

open AlgebraicGeometry TopologicalSpace
namespace Cartier473

/-- On a chart cover the colon tests suffice for component avoidance. -/
theorem avoids_of_chart_colons {X : Scheme.{0}} [NoetherianSpace X]
    (H : X.IdealSheafData) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1)
    (R : ι → Type) [∀ i, CommRing (R i)]
    (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (e : ∀ i, (R i ⧸ J i) ≃+* Γ(X, (U i).1))
    (hc : ∀ i, {t : R i | h i * t ∈ J i} = (J i : Set (R i)))
    (eq : ∀ i, H.ideal (U i) = Ideal.span {e i (Ideal.Quotient.mk (J i) (h i))}) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  apply germ_dense04_avoids H U cover
  intro i
  exact ⟨_, eq i, germ_local04 (J i) (h i) (e i) (hc i)⟩

end Cartier473
