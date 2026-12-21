import Image06
import Cover06
import Surj06
import Colon06
import Power06
import Cartier473Smooth

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem join06 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (power : d.ker ^ (2 * N) = H.comap i)
    (x : X) (W : X.affineOpens) (hw : x ∈ W.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  let U := fun j => cover06 i (V j)
  let q := fun j => (i.appLE (V j).1 (U j).1 le_rfl).hom
  have eq : ∀ j, (H.comap i).ideal (U j) = Ideal.span {q j (h j)} :=
    fun j => H.cartier473_pull_span i (V j) (U j) le_rfl (h j) (eqs j)
  refine image06 d i N hN U (cover06_covers i V cover) V (fun _ => le_rfl)
    (fun j => closed_appLE_surjective i (V j)) h
    (fun j => dense_kernel_colon06 (H.comap i) avoids (U j) (q j) (h j) (eq j))
    ?_ x W hw
  intro j
  apply (sheaf_power06 d.ker (U j) (q j) (closed_appLE_surjective i (V j))
    ((d ≫ i).ker.ideal (V j)) (h j) (2 * N)
    (closedImage06 d i (V j) (U j) le_rfl)).mp
  rw [power]
  exact eq j

end Cartier473
