import Ext09

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem ext12 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ)
    {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    : d.ker ^ (2 * N) = H.comap i ↔ ∀ j,
      ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j) =
      Ideal.span {h j} ⊔ i.ker.ideal (V j) := by
  refine ⟨?_, ext09 d i N V cover H h eqs⟩
  intro power j
  let U := cover06 i (V j)
  let q := (i.appLE (V j).1 U.1 le_rfl).hom
  have ker : RingHom.ker q = i.ker.ideal (V j) := closed_appLE_ker i (V j)
  rw [← ker]
  apply (sheaf_power06 d.ker U q (closed_appLE_surjective i (V j))
    ((d ≫ i).ker.ideal (V j)) (h j) (2 * N)
    (closedImage06 d i (V j) U le_rfl)).mp
  rw [power]
  exact H.cartier473_pull_span i (V j) U le_rfl (h j) (eqs j)

end Cartier473
