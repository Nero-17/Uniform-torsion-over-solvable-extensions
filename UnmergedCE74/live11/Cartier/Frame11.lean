import Join09
import ChartBundle
import Cartier473Stalk
import Join06
import Ext09

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem frame11 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ j, ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j) =
      Ideal.span {h j} ⊔ i.ker.ideal (V j)) :
    ∀ (x : X) (W T : X.affineOpens) (hw : x ∈ W.1) (ht : x ∈ T.1),
      ∃ a b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Ideal.map (X.presheaf.germ T.1 x ht).hom (d.ker.ideal T) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) ∧
        ∃! u : (X.presheaf.stalk x)ˣ, b = a * (u : X.presheaf.stalk x) ∧
          b ^ (2 * N) = a ^ (2 * N) * ((u ^ (2 * N) : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) := by
  intro x W T hw ht
  have localGen := (join09 f d i N hN V cover H h eqs avoids tests).2
  obtain ⟨a, ga, reg⟩ := localGen x W hw
  obtain ⟨b, gb, _⟩ := localGen x T ht
  refine ⟨a, b, ga, gb, reg, chart_bundle_transition a b N reg ?_⟩
  exact ga.symm.trans ((d.ker.cartier473_germ_eq (U := W) (V := T) hw ht).trans gb)

end Cartier473
