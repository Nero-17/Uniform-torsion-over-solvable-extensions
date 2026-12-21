import HilbertUniversalDivisor
import InputLevel

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

theorem hilbertFamilyRestrictedCartier (V : Type) [AddCommGroup V]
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
    (ambient divisor : Polynomial ℤ) (twist : ℕ → ℤ)
    (positiveTail : ∀ t : ℕ, cutoff < t → 0 ≤ ambient.eval (t : ℤ) ∧ 0 ≤ twist t)
    (seq : ∀ t : ℕ, cutoff < t →
      twist t + divisor.eval (t : ℤ) = ambient.eval (t : ℤ))
    (divisorRR : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (ambient.eval (t : ℤ))^2 = (Nat.card {x : V // f x = 0} : ℤ) ∧
      (twist t)^2 = (Nat.card {x : V // f x - x = 0} : ℤ)) 
    {T : Scheme.{0}} (j : A ⟶ T) [Smooth (pullback.snd h b)]
    (J : A.IdealSheafData) (H : T.IdealSheafData)
    (avoids : ∀ C ∈ irreducibleComponents ↥(pullback h b : Scheme.{0}),
      ¬ C ⊆ ((H.comap (pullback.fst h b ≫ j)).support : Set ↥(pullback h b : Scheme.{0})))
    (tests : ∀ x : ↥(pullback h b : Scheme.{0}), ∃ U : T.affineOpens, ∃ W : (pullback h b).affineOpens,
      x ∈ W.1 ∧ ∃ hw : W.1 ≤ (pullback.fst h b ≫ j) ⁻¹ᵁ U.1, ∃ K : Ideal Γ(T, U.1),
        (J.comap (pullback.fst h b)).ideal W = Ideal.map ((pullback.fst h b ≫ j).appLE U.1 W.1 hw).hom K ∧
        K ^ (2 * level m) ⊔ (pullback.fst h b ≫ j).ker.ideal U = H.ideal U ⊔ (pullback.fst h b ≫ j).ker.ideal U ∧
        ∃ s : Γ(T, U.1), H.ideal U = Ideal.span {s}) :
    (ambient = (C (2*(level m : ℤ)) * X)^(4*m) ∧
      divisor = (C (2*(level m : ℤ)) * X)^(4*m) -
        (C (2*(level m : ℤ)) * X - 1)^(4*m)) ∧
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) ∧
    ∀ (p : ↥(pullback h b : Scheme.{0})) (U : (pullback h b).affineOpens) (hp : p ∈ U.1),
      ∃ g : (pullback h b).presheaf.stalk p,
        Ideal.map ((pullback h b).presheaf.germ U.1 p hp).hom ((J.comap (pullback.fst h b)).ideal U) =
          Ideal.span {g} ∧
        Function.Injective (fun t : (pullback h b).presheaf.stalk p => g * t) := by
  exact ⟨hilbertDivisorPolynomialOfHyperplane V h d a ha z hz b coords zero add e φ hφ
    m cutoff hyperplane ambient divisor twist torsion positiveTail seq divisorRR,
    hilbertFamilyGraphCartierAmbient V h d a ha z hz b coords zero add e φ hφ
      m cutoff hyperplane P torsion nonneg rr (pullback.fst h b ≫ j)
      (J.comap (pullback.fst h b)) H avoids tests⟩

end Q473Plus.Effect.Payload
