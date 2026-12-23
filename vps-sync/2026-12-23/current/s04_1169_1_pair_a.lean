import Mathlib
import Cartier473Pull

open AlgebraicGeometry CategoryTheory

namespace Q473.CE74

universe u

set_option backward.isDefEq.respectTransparency false in
theorem hyperplanePower1169 {X P : Scheme.{u}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData) (N : ℕ)
    (heq : I ^ (2 * N) = H.comap i)
    (U : P.affineOpens) (W : X.affineOpens) (hw : W.1 ≤ i ⁻¹ᵁ U.1)
    (s : Γ(P, U.1)) (hs : H.ideal U = Ideal.span {s}) :
    let a := (i.appLE U.1 W.1 hw).hom s
    I.ideal W ^ (2 * N) = Ideal.span {a} ∧
    ∀ (V : X.affineOpens) (hv : V ≤ W),
      let r := (X.presheaf.map (homOfLE (show V.1 ≤ W.1 from hv)).op).hom
      Ideal.map r (I.ideal W ^ (2 * N)) = I.ideal V ^ (2 * N) ∧
      I.ideal V ^ (2 * N) = Ideal.span {r a} := by
  intro a
  have chart : I.ideal W ^ (2 * N) = Ideal.span {a} := by
    change (I ^ (2 * N)).ideal W = _
    rw [heq]
    exact H.cartier473_pull_span i U W hw s hs
  refine ⟨chart, ?_⟩
  intro V hv r
  have restrictPower : Ideal.map r (I.ideal W ^ (2 * N)) = I.ideal V ^ (2 * N) := by
    rw [Ideal.map_pow]
    exact congrArg (fun J : Ideal Γ(X, V.1) => J ^ (2 * N)) (I.map_ideal hv)
  refine ⟨restrictPower, ?_⟩
  rw [← restrictPower, chart, Ideal.map_span, Set.image_singleton]

end Q473.CE74

#print axioms Q473.CE74.hyperplanePower1169
