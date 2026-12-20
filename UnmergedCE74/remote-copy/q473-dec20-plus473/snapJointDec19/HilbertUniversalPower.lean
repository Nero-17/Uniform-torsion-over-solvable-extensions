import HilbertUniversalSegre

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

theorem hilbertGraphPolynomialOfHyperplane (V : Type) [AddCommGroup V]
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
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ)) :
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) := by
  refine hilbert_universal_segre_polynomial V m cutoff P torsion nonneg ?_
  intro t ht
  have pow := hilbert_fibre_power V h d a ha z hz b coords zero add e φ hφ
    (level m) hyperplane t
  have eq := rr t ht
  dsimp only at eq
  simp only [pow] at eq
  exact eq

end Q473Plus.Effect.Payload
