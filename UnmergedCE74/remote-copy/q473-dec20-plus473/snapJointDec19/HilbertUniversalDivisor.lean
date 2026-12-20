import HilbertUniversalPower

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

private theorem hilbertDivisorTail (cutoff : ℕ) (P Q : Polynomial ℤ)
    (values : ∀ t : ℕ, cutoff < t → P.eval (t : ℤ) = Q.eval (t : ℤ)) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective
    (f := fun n : ℕ => ((cutoff + n + 1 : ℕ) : ℤ)) ?_).mono ?_
  · intro i j hij
    dsimp at hij
    omega
  · rintro _ ⟨n,rfl⟩
    exact values (cutoff + n + 1) (by omega)

theorem hilbertDivisorPolynomialOfHyperplane (V : Type) [AddCommGroup V]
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
    (ambient divisor : Polynomial ℤ) (twist : ℕ → ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ ambient.eval (t : ℤ) ∧ 0 ≤ twist t)
    (seq : ∀ t : ℕ, cutoff < t →
      twist t + divisor.eval (t : ℤ) = ambient.eval (t : ℤ))
    (rr : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (ambient.eval (t : ℤ))^2 = (Nat.card {x : V // f x = 0} : ℤ) ∧
      (twist t)^2 = (Nat.card {x : V // f x - x = 0} : ℤ)) :
    ambient = (C (2*(level m : ℤ)) * X)^(4*m) ∧
    divisor = (C (2*(level m : ℤ)) * X)^(4*m) -
      (C (2*(level m : ℤ)) * X - 1)^(4*m) := by
  have values (t : ℕ) (ht : cutoff < t) :
      ambient.eval (t : ℤ) = (2*(level m : ℤ)*t)^(4*m) ∧
      divisor.eval (t : ℤ) = (2*(level m : ℤ)*t)^(4*m) -
        (2*(level m : ℤ)*t-1)^(4*m) := by
    have pow := hilbert_fibre_power V h d a ha z hz b coords zero add e φ hφ
      (level m) hyperplane t
    have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
    have ht' : 0 < t := Nat.zero_lt_of_lt ht
    have hprod : 0 < (level m : ℤ)*t := by positivity
    have pos : 0 < 2*(level m : ℤ)*t-1 := by rw [mul_assoc]; omega
    have sub (x : V) : (2*(level m : ℤ)*t) • x - x =
        (2*(level m : ℤ)*t-1) • x := by rw [sub_smul, one_smul]
    have eq := rr t ht
    dsimp only at eq
    simp only [pow, sub] at eq
    obtain ⟨ha',hw⟩ := eq
    have root (s u : ℤ) (hs : 0 < s) (hu : 0 ≤ u)
        (sq : u^2 = (Nat.card (HilbertTorsion V s) : ℤ)) : u = s^(4*m) := by
      rw [torsion _ hs, mul_comm 2 (4*m), pow_mul] at sq
      exact (sq_eq_sq₀ hu (by positivity)).mp sq
    have hA := root (2*(level m : ℤ)*t) _ (by positivity) (nonneg t ht).1 ha'
    have hW := root _ _ pos (nonneg t ht).2 hw
    refine ⟨hA, ?_⟩
    rw [← hA, ← hW, ← seq t ht]
    abel
  constructor
  · apply hilbertDivisorTail cutoff
    intro t ht
    simpa using (values t ht).1
  · apply hilbertDivisorTail cutoff
    intro t ht
    simpa using (values t ht).2

end Q473Plus.Effect.Payload
