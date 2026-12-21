import Upper26
import Lower26
open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
open scoped Pointwise in
theorem joinUpper28 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type} [DecidableEq ι] (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    [∀ j, DecidableEq Γ(P, (V j).1)]
    (g : ∀ j, Finset Γ(P, (V j).1))
    (hg : ∀ j, Ideal.span (↑(g j) : Set Γ(P, (V j).1)) = (d ≫ i).ker.ideal (V j))
    {k : Type} [CommRing k] [DecidableEq (MvPolynomial ι k)]
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k)
    (G : Finset (MvPolynomial ι k)) (D₀ : ℕ)
    (gen : Ideal.span (↑G : Set (MvPolynomial ι k)) = K)
    (deg : ∀ a ∈ G ^ (2 * N), ∃ d ≤ D₀, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D₀ →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J)
    (φ : ∀ j, MvPolynomial ι k →+* Γ(P, (V j).1))
    (eqK : ∀ j, Ideal.map (φ j) K = (d ≫ i).ker.ideal (V j))
    (eqJ : ∀ j, Ideal.map (φ j) J = i.ker.ideal (V j))
    (m : ℕ) (hz : ∀ j, φ j (MvPolynomial.X j) = 1)
    (hh : ∀ j, φ j L = h j)
    {α β : Type*} (s : ι → Finset α) (t : ι → Finset β)
    (c p : ι → α → MvPolynomial ι k) (b q : ι → β → MvPolynomial ι k)
    (hp : ∀ j, ∀ a ∈ s j, φ j (p j a) ∈ (g j) ^ (2 * N))
    (hq : ∀ j, ∀ a ∈ t j, φ j (q j a) ∈ i.ker.ideal (V j))
    (cert : ∀ j, (MvPolynomial.X j) ^ m * L = (∑ a ∈ s j, c j a * p j a) +
      (∑ a ∈ t j, b j a * q j a)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  refine joinLower26 f d i N hN V cover H h eqs avoids g hg ?_ φ
    MvPolynomial.X L m hz hh s t c p b q hp hq cert
  intro j a ha
  have hu := upper26 j (φ j) (hz j) K J L G N D₀ gen deg test
  rw [eqK j, eqJ j, hh j] at hu
  apply hu
  rw [← hg j, ← products_span09]
  exact Ideal.subset_span ha

end Cartier473
