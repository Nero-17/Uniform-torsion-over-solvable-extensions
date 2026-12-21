import ActualStalk
import Power06
import Image06
import Cover06
import Surj06

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem ext09 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ)
    {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (tests : ∀ j, ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j) =
      Ideal.span {h j} ⊔ i.ker.ideal (V j)) :
    d.ker ^ (2 * N) = H.comap i := by
  apply actualStalkExt
  intro x
  obtain ⟨j, hx⟩ := cover06_covers i V cover x
  let U := cover06 i (V j)
  let q := (i.appLE (V j).1 U.1 le_rfl).hom
  have ker : RingHom.ker q = i.ker.ideal (V j) := closed_appLE_ker i (V j)
  have chart : (d.ker ^ (2 * N)).ideal U = (H.comap i).ideal U := by
    refine Eq.trans ?_ (H.cartier473_pull_span i (V j) U le_rfl (h j) (eqs j)).symm
    apply (sheaf_power06 d.ker U q (closed_appLE_surjective i (V j))
      ((d ≫ i).ker.ideal (V j)) (h j) (2 * N)
      (closedImage06 d i (V j) U le_rfl)).mpr
    rw [ker]
    exact tests j
  exact ⟨U, hx, congrArg (Ideal.map (X.presheaf.germ U.1 x hx).hom) chart⟩

end Cartier473
