import O05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem q11_marked_points_collision (u C : ℕ)
    {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (primes : Finset ℕ) (count : primes.card = C + 1)
    (prime : ∀ p ∈ primes, Nat.Prime p)
    (coprime : ∀ p ∈ primes, Nat.Coprime p 3)
    (a b : ↥primes → ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (inverse : ∀ p, Function.LeftInverse (b p) (a p))
    (A : ↥primes → GroundMap X X)
    (clear : ∀ p x, p.val • (a p x).val = (A p).pts x.val)
    {YL : Type*} [Fintype YL] (bound : Fintype.card YL ≤ C)
    (point : ↥primes → YL)
    (classify : ∀ p q, point p = point q →
      ∃ f : X.Points ≃+ X.Points, ∀ w, f (b p (α w)).val = (b q (α w)).val) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧ Nat.Prime p.val ∧ Nat.Prime q.val ∧
      point p = point q ∧ ∃ f : X.Points ≃+ X.Points,
      (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
      ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
        f (σ • x.val) = σ • f x.val := by
  classical
  have not_inj : ¬ Function.Injective point := by
    intro inj
    have h := (Fintype.card_le_of_injective point inj).trans bound
    rw [Fintype.card_coe, count] at h
    exact Nat.not_succ_le_self C h
  unfold Function.Injective at not_inj
  push_neg at not_inj
  obtain ⟨p, q, same, ne⟩ := not_inj
  obtain ⟨f, marked⟩ := classify p q same
  refine ⟨p, q, fun e => ne (Subtype.ext e), prime _ p.property,
    prime _ q.property, same, f, marked, ?_⟩
  exact o05_forward_integral_descent u α (a p) (b p) (a q) (b q)
    (inverse p) (inverse q) (A p) (A q) p.val q.val
    (coprime _ p.property) (coprime _ q.property) (clear p) (clear q) f marked

end Q473Plus.Effect.RankTables
