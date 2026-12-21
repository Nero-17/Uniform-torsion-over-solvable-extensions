import Join09
import Finite09

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
open scoped Pointwise in
theorem joinFinite09 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type*} (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    [∀ j, DecidableEq Γ(P, (V j).1)]
    (g : ∀ j, Finset Γ(P, (V j).1))
    (hg : ∀ j, Ideal.span (↑(g j) : Set Γ(P, (V j).1)) = (d ≫ i).ker.ideal (V j))
    (forward : ∀ j, ∀ a ∈ (g j) ^ (2 * N), a ∈ Ideal.span {h j} ⊔ i.ker.ideal (V j))
    (reverse : ∀ j, h j ∈ ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  apply join09 f d i N hN V cover H h eqs avoids
  intro j
  apply (finite09 ((d ≫ i).ker.ideal (V j)) (i.ker.ideal (V j))
    (Ideal.span {h j}) N (g j) {h j} (hg j) (by simp)).mpr
  exact ⟨forward j, by simpa only [Finset.mem_singleton, forall_eq] using reverse j⟩

end Cartier473
