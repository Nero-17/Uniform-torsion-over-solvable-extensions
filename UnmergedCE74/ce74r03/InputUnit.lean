import RealStalk
import RealUnit

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem inputUnit {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] {ι : Type*}
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ) (hn : 0 < N)
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (s : ∀ j, Γ(X, (U j).1))
    (hs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) ∧
      ∃ j, ∃ hj : p ∈ (U j).1, ∃! u : (X.presheaf.stalk p)ˣ,
        (X.presheaf.germ (U j).1 p hj).hom (s j) =
          a ^ (2 * N) * (u : X.presheaf.stalk p) := by
  obtain ⟨a, gen, reg⟩ := realStalkCartier f I H U cover N hn eqs
    (fun j => ⟨s j, hs j⟩) avoids p V hp
  obtain ⟨j, hj, compare⟩ := realUnit I U cover N s
    (fun k => (eqs k).trans (hs k)) p V hp
  exact ⟨a, gen, reg, j, hj, compare a gen reg⟩

end Cartier473
