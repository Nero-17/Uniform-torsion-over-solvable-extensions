import JoinFinite09
import Lower24

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
open scoped Pointwise in
theorem joinLower26 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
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
    {R : Type*} [CommRing R] (φ : ∀ j, R →+* Γ(P, (V j).1))
    (z : ι → R) (L : R) (m : ℕ) (hz : ∀ j, φ j (z j) = 1)
    (hh : ∀ j, φ j L = h j)
    {α β : Type*} (s : ι → Finset α) (t : ι → Finset β)
    (c p : ι → α → R) (b q : ι → β → R)
    (hp : ∀ j, ∀ a ∈ s j, φ j (p j a) ∈ (g j) ^ (2 * N))
    (hq : ∀ j, ∀ a ∈ t j, φ j (q j a) ∈ i.ker.ideal (V j))
    (cert : ∀ j, (z j) ^ m * L = (∑ a ∈ s j, c j a * p j a) +
      (∑ a ∈ t j, b j a * q j a)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  refine joinFinite09 f d i N hN V cover H h eqs avoids g hg forward ?_
  intro j
  rw [← hh j]
  exact lower_columns24 (φ j) (z j) L m (2 * N) (hz j) _ _ (g j) (hg j)
    (s j) (t j) (c j) (p j) (b j) (q j) (hp j) (hq j) (cert j)
end Cartier473
