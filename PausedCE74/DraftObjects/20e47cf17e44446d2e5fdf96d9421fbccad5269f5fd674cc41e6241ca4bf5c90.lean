import HilbertUniversalPower
import Join05

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

set_option backward.isDefEq.respectTransparency false in
theorem hilbertGraphCoveredLevel06 (V : Type) [AddCommGroup V]
    {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    (coords : V ≃ HilbertFibre h b)
    (zero : coords 0 = unitPoint z hz b)
    (add : ∀ x y, coords (x + y) = HilbertGroup.sum a ha (coords x) (coords y))
    (e : HilbertFibre h b ≃ HilbertFibre d b)
    (φ : A ⟶ D) (hφ : φ ≫ d = h) (m cutoff : ℕ)
    (hyperplane : ∀ x : HilbertFibre h b,
      (e (multiple a ha z hz x (2*level m))).val = x.val ≫ φ)
    (P : Polynomial ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ P.eval (t : ℤ))
    (rr : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (P.eval (t : ℤ))^2 = (Nat.card {p : V × V //
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ))
    {B : Scheme.{0}} (δ : B ⟶ pullback h b) [IsClosedImmersion δ]
    {ι : Type*} (U : ι → (pullback h b).affineOpens)
    (cover : ∀ x : ↥(pullback h b : Scheme.{0}), ∃ j, x ∈ (U j).1)
    {R : ι → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(pullback h b, (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (K : ∀ j, Ideal (R j)) (s : ∀ j, R j)
    (image : ∀ j, δ.ker.ideal (U j) = Ideal.map (q j) (K j))
    (colon : ∀ j, {z : R j | s j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set (R j)))
    (power : ∀ j, K j ^ (2 * level m) ⊔ RingHom.ker (q j) =
      Ideal.span {s j} ⊔ RingHom.ker (q j)) :
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) ∧
    ∀ (x : ↥(pullback h b : Scheme.{0})) (V : (pullback h b).affineOpens) (hv : x ∈ V.1),
    ∃ a : (pullback h b).presheaf.stalk x,
      Ideal.map ((pullback h b).presheaf.germ V.1 x hv).hom (δ.ker.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : (pullback h b).presheaf.stalk x => a * t) := by
  exact ⟨hilbertGraphPolynomialOfHyperplane V h d a ha z hz b coords zero add e φ hφ
    m cutoff hyperplane P torsion nonneg rr,
    Cartier473.join05 δ.ker (level m) (Nat.zero_lt_of_lt (level_large m))
      U cover q surj K s image colon power⟩

end Q473Plus.Effect.Payload

