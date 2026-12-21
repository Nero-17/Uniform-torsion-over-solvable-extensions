import B01ColonAvoids

open AlgebraicGeometry TopologicalSpace
namespace Cartier473

/-- On a chart cover the colon tests suffice for component avoidance. -/
theorem f10_avoids_of_quotient {X : Scheme.{0}} [NoetherianSpace X]
    (H : X.IdealSheafData) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1)
    (R : ι → Type) [∀ i, CommRing (R i)]
    (h : ∀ i, R i) (q : ∀ i, R i →+* Γ(X, (U i).1))
    (surj : ∀ i, Function.Surjective (q i))
    (hc : ∀ i, {t : R i | h i * t ∈ RingHom.ker (q i)} = (RingHom.ker (q i) : Set (R i)))
    (eq : ∀ i, H.ideal (U i) = Ideal.span {q i (h i)}) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  exact avoids_of_chart_colons H U cover R (fun i => RingHom.ker (q i)) h
    (fun i => RingHom.quotientKerEquivOfSurjective (surj i)) hc eq
end Cartier473
