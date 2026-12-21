import ActualStalk
import FamilyGerms
import Cartier473Hyperplane

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem fixedGroupPower04 {A S P : Scheme.{0}} (h : A ⟶ S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    (i : (pullback h b : Scheme.{0}) ⟶ P) (I : ((pullback h b : Scheme.{0})).IdealSheafData)
    (H : P.IdealSheafData) (N : ℕ) {ι : Type*}
    (U : ι → ((pullback h b : Scheme.{0})).affineOpens)
    (cover : ∀ x : (pullback h b : Scheme.{0}), ∃ j, x ∈ (U j).1)
    (tests : ∀ j, ∃ V : P.affineOpens, ∃ hv : (U j).1 ≤ i ⁻¹ᵁ V.1,
      ∃ s : Γ(P, V.1), H.ideal V = Ideal.span {s} ∧
        (I.ideal (U j)) ^ (2 * N) = Ideal.span {(i.appLE V.1 (U j).1 hv).hom s}) :
    I ^ (2 * N) = H.comap i := by
  have eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = (H.comap i).ideal (U j) := by
    intro j
    obtain ⟨V, hv, s, hs, power⟩ := tests j
    exact power.trans (H.cartier473_pull_span i V (U j) hv s hs).symm
  apply actualPowerExt
  intro x
  obtain ⟨j, hx⟩ := cover x
  exact ⟨U j, hx, family_germs_of_cover I (H.comap i) U cover (2 * N) eqs x (U j) hx⟩

end Cartier473

