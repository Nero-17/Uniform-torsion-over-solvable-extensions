import ChartGenerators
import FamilyQuotient
import Cartier473Stalk

open AlgebraicGeometry CategoryTheory

namespace Cartier473

/-- Test the ambient generators modulo the equations of the source.
The output germ may be computed on a different source neighbourhood. -/
theorem germ_power_of_finite_ambient_tests {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (U : P.affineOpens) (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1)
    (K : Ideal Γ(P, U)) (N : ℕ)
    (divisor : I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K)
    (s t : Finset Γ(P, U))
    (hs : Ideal.span (↑s : Set Γ(P, U)) = K ^ (2 * N))
    (ht : Ideal.span (↑t : Set Γ(P, U)) = H.ideal U)
    (forward : ∀ a ∈ s, a ∈ H.ideal U ⊔ i.ker.ideal U)
    (backward : ∀ b ∈ t, b ∈ K ^ (2 * N) ⊔ i.ker.ideal U)
    (x : X) (hx : x ∈ V.1) (W : X.affineOpens) (hw : x ∈ W.1) :
    (Ideal.map (X.presheaf.germ W.1 x hw).hom (I.ideal W)) ^ (2 * N) =
      Ideal.map (X.presheaf.germ W.1 x hw).hom ((H.comap i).ideal W) := by
  have eqn := (chart_power_sup_iff_generators (i.ker.ideal U) K (H.ideal U)
    (2 * N) s t hs ht).mpr ⟨forward, backward⟩
  have eqV := family_chart_power_of_divisor i I H U V h K N divisor eqn
  rw [I.cartier473_germ_eq (U := W) (V := V) hw hx,
    (H.comap i).cartier473_germ_eq (U := W) (V := V) hw hx,
    ← Ideal.map_pow, eqV]

end Cartier473
