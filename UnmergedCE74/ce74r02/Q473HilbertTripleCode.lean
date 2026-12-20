import HilbertUniversalDivisor

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

theorem hilbertTripleSearchInput (V : Type) [AddCommGroup V]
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
    (ambient divisor graph : Polynomial ℤ) (twist : ℕ → ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ ambient.eval (t : ℤ) ∧ 0 ≤ twist t)
    (seq : ∀ t : ℕ, cutoff < t →
      twist t + divisor.eval (t : ℤ) = ambient.eval (t : ℤ))
    (rrDiv : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (ambient.eval (t : ℤ))^2 = (Nat.card {x : V // f x = 0} : ℤ) ∧
      (twist t)^2 = (Nat.card {x : V // f x - x = 0} : ℤ)) 
    (nonnegGraph : ∀ t : ℕ, cutoff < t → 0 ≤ graph.eval (t : ℤ))
    (rrGraph : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (graph.eval (t : ℤ))^2 = (Nat.card {p : V × V //
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ)) :
    ∀ {R : Type} (search : Polynomial ℤ × Polynomial ℤ × Polynomial ℤ → R),
      search (ambient, divisor, graph) =
        search ((C (2*(level m : ℤ)) * X)^(4*m),
          (C (2*(level m : ℤ)) * X)^(4*m) - (C (2*(level m : ℤ)) * X - 1)^(4*m),
          C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m)) := by
  obtain ⟨ha₁, hd₁⟩ := hilbertDivisorPolynomialOfHyperplane V h d a ha z hz b
    coords zero add e φ hφ m cutoff hyperplane ambient divisor twist torsion nonneg seq rrDiv
  have hg₁ := hilbertGraphPolynomialOfHyperplane V h d a ha z hz b
    coords zero add e φ hφ m cutoff hyperplane graph torsion nonnegGraph rrGraph
  intro R search
  rw [ha₁, hd₁, hg₁]

#print axioms hilbertTripleSearchInput
end Q473Plus.Effect.Payload
