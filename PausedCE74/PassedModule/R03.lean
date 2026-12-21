import Q03
import Q11

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem r03_collision_level_three (u C : ℕ) (hu : 0 < u)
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
      ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points 3)),
        f.symm (σ • f (σ⁻¹ • x.val)) = x.val := by
  obtain ⟨p, q, ne, pp, pq, same, f, marked, _⟩ :=
    q11_marked_points_collision u C α primes count prime coprime a b inverse A clear
      bound point classify
  refine ⟨p, q, ne, pp, pq, same, f, marked, ?_⟩
  intro σ x
  have hx : (3 ^ u) • x.val = 0 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    rw [hv, pow_succ, mul_smul, x.property, smul_zero]
  exact q03_conjugate_difference_level_identity u α (a p) (b p) (a q) (b q)
    (inverse p) (inverse q) (A p) (A q) p.val q.val (coprime _ p.property)
    (coprime _ q.property) (clear p) (clear q) f marked σ ⟨x.val, hx⟩

end Q473Plus.Effect.RankTables
