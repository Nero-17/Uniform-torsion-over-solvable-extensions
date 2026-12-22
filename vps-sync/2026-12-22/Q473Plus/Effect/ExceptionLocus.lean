import Q473Plus.Effect.OutputOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    {X : Scheme.{0}} (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

theorem exception_locus (α : K) (x : Fin n → R) (p : Poly) :
    exceptionSet j α x p =
      (X.basicOpen (chartLift j (aeval x (polynomialValue α n p))) : Set X)ᶜ := by
  rw [polynomial_eval,exceptionSet,patch_basic]

theorem outside_germ (α : K) (x : Fin n → R) (p : Poly) (z : X) :
    z ∉ exceptionSet j α x p ↔ ∃ h : z ∈ j ''ᵁ ⊤,
      IsUnit (X.presheaf.germ _ z h (chartLift j (aeval x (polynomialValue α n p)))) := by
  rw [exception_locus,Set.notMem_compl_iff]
  exact X.mem_basicOpen'' _ _
end
end Q473Plus.Effect.Payload
