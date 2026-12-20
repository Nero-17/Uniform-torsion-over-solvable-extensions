import Join06
import GermFrame04
import FamilyUnit
import GermJoin04
import Image06
import Cover06
import Surj06
import Colon06
import Power06
import Cartier473Smooth

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem frame09 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (power : d.ker ^ (2 * N) = H.comap i)
    (x : X) (W : X.affineOpens) (hw : x ∈ W.1) :
    ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        ↥(Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W)),
    ∃ E : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        ↥((Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W)) ^ (2 * N)),
      Function.Injective (fun t : X.presheaf.stalk x => (e 1 : X.presheaf.stalk x) * t) ∧
      (∀ t, (E t : X.presheaf.stalk x) = (e 1 : X.presheaf.stalk x) ^ (2 * N) * t) ∧
      ∃ j, ∃ hj : x ∈ (cover06 i (V j)).1, ∃! u : (X.presheaf.stalk x)ˣ,
        (X.presheaf.germ (cover06 i (V j)).1 x hj).hom
          ((i.appLE (V j).1 (cover06 i (V j)).1 le_rfl).hom (h j)) =
          (E (u : X.presheaf.stalk x) : X.presheaf.stalk x) := by
  obtain ⟨a, gen, reg⟩ := join06 f d i N hN V cover H h eqs avoids power x W hw
  obtain ⟨e, he⟩ := regularIdealFrame _ a gen reg
  have one : (e 1 : X.presheaf.stalk x) = a := by rw [he 1, mul_one]
  obtain ⟨j, hj⟩ := cover06_covers i V cover x
  let U := cover06 i (V j)
  let s := (i.appLE (V j).1 U.1 le_rfl).hom (h j)
  have hs : (d.ker ^ (2 * N)).ideal U = Ideal.span {s} := by
    rw [power]
    exact H.cartier473_pull_span i (V j) U le_rfl (h j) (eqs j)
  have powEq := d.ker.cartier473_germ_pow_span (U := U) (V := W) hj hw (2 * N) s hs
  have cmp := familyUnit _ a _ N gen reg powEq
  obtain ⟨E, hE, coord⟩ := germFrame04 _ e N ((X.presheaf.germ U.1 x hj).hom s)
    (by rw [one]; exact cmp)
  refine ⟨e, E, ?_, hE, j, hj, coord⟩
  rw [one]
  exact reg

end Cartier473
