import MetricSource

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

/-- The two equivariance laws use the same action on pairing values.
Detection only concerns equality of the two maps on torsion. -/
theorem definedOver_of_weil {K D : Type} [Field K] [AddCommGroup D]
    (X : AbelianVariety K) (p : X.Points →+ D)
    (action : Field.absoluteGaloisGroup K → D → D)
    (stable : ∀ a (n : ℕ) (z : D), 0 < n → n • z = 0 → n • action a z = 0)
    {W : ℕ → Type} (pair : ∀ n, X.Points → D → W n)
    (twist : ∀ n, Field.absoluteGaloisGroup K → W n → W n)
    (weil : ∀ n : ℕ, 0 < n → ∀ a (x : X.Points) z, n • x = 0 → n • z = 0 →
      pair n (a • x) (action a z) = twist n a (pair n x z))
    (polarized : ∀ n : ℕ, 0 < n → ∀ (a : Field.absoluteGaloisGroup K) (x y : X.Points),
      n • x = 0 → n • y = 0 →
      pair n (a • x) (p (a • y)) = twist n a (pair n x (p y)))
    (right : ∀ n : ℕ, 0 < n → ∀ z w : D, n • z = 0 → n • w = 0 →
      (∀ x : X.Points, n • x = 0 → pair n x z = pair n x w) → z = w)
    (detect : ∀ a, (∀ n : ℕ, 0 < n → ∀ y : X.Points, n • y = 0 →
      p (a • y) = action a (p y)) → ∀ y, p (a • y) = action a (p y)) :
    ∀ a x, p (a • x) = action a (p x) := by
  intro a
  apply detect a
  intro n hn y hy
  have hp : n • p y = 0 := by rw [← map_nsmul, hy, map_zero]
  refine right n hn _ _ ?_ (stable a n _ hn hp) ?_
  · rw [← map_nsmul, ← smul_comm a n y, hy, smul_zero, map_zero]
  · intro x hx
    have hi : n • (a⁻¹ • x) = 0 := by rw [← smul_comm a⁻¹ n x, hx, smul_zero]
    have eq := (polarized n hn a (a⁻¹ • x) y hi hy).trans
      (weil n hn a (a⁻¹ • x) (p y) hi hp).symm
    simpa only [smul_inv_smul] using eq

end Q473Plus.Effect.RankTables
