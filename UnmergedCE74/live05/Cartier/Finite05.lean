import GermFinite04
import B1169

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem regular_generator_of_finite_ambient_tests {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (U : P.affineOpens) (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1)
    (K : Ideal Γ(P, U)) (N : ℕ) (hN : 0 < N)
    (divisor : I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K)
    (s : Finset Γ(P, U)) (r : Γ(P, U))
    (hs : Ideal.span (↑s : Set Γ(P, U)) = K ^ (2 * N))
    (hr : H.ideal U = Ideal.span {r})
    (forward : ∀ a ∈ s, a ∈ H.ideal U ⊔ i.ker.ideal U)
    (backward : r ∈ K ^ (2 * N) ⊔ i.ker.ideal U)
    (x : X) (hx : x ∈ V.1)
    (regular : Function.Injective (fun t : X.presheaf.stalk x =>
      (X.presheaf.germ V.1 x hx).hom ((i.appLE U.1 V.1 h).hom r) * t))
    (W : X.affineOpens) (hw : x ∈ W.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ W.1 x hw).hom (I.ideal W) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  classical
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega)
    ((X.presheaf.germ V.1 x hx).hom ((i.appLE U.1 V.1 h).hom r)) regular
  have e := germ_power_of_finite_ambient_tests i I H U V h K N divisor s {r}
    hs (by simp [hr]) forward (by simpa using backward) x hx W hw
  rw [e, (H.comap i).cartier473_germ_eq (U := W) (V := V) hw hx,
    H.cartier473_pull_span i U V h r hr, Ideal.map_span, Set.image_singleton]

end Cartier473
