import HilbertUniversalPower

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

theorem hilbertGraphPolynomialOfGeometricKernel (V : Type) [AddCommGroup V]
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
    (count : ∀ n : ℕ, 0 < n →
      (Nat.card {x : HilbertFibre h b //
        x.val ≫ (multiplication a ha z hz n).val = (unitPoint z hz b).val} : ℤ) =
          (n : ℤ)^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ P.eval (t : ℤ))
    (rr : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (P.eval (t : ℤ))^2 = (Nat.card {p : V × V //
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ)) :
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) := by
  refine hilbertGraphPolynomialOfHyperplane V h d a ha z hz b coords zero add e φ hφ
    m cutoff hyperplane P ?_ nonneg rr
  intro s hs
  have pos : 0 < s.toNat := by omega
  have cast : (s.toNat : ℤ) = s := by omega
  have eqv : HilbertTorsion V s ≃ {x : HilbertFibre h b //
      x.val ≫ (multiplication a ha z hz s.toNat).val = (unitPoint z hz b).val} := by
    apply Equiv.subtypeEquiv coords
    intro x
    have pow (n : ℕ) : multiple a ha z hz (coords x) n = coords (n • x) := by
      induction n with
      | zero => rw [zero_smul,zero]; rfl
      | succ n ih => rw [multiple,ih,succ_nsmul,add]
    rw [multiplication_apply, pow, ← zero]
    have sm : s.toNat • x = s • x := by
      calc
        s.toNat • x = (s.toNat : ℤ) • x := by norm_cast
        _ = s • x := by rw [cast]
    rw [sm]
    exact ⟨fun hzero => by rw [hzero], fun hx => coords.injective (Subtype.ext hx)⟩
  rw [Nat.card_congr eqv, count _ pos, cast]

end Q473Plus.Effect.Payload
