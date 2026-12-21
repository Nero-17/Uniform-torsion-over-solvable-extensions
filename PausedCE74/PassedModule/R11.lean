import Q11
import N05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem r11_chart_collision (u C : ℕ)
    {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (primes : Finset ℕ) (count : primes.card = C + 1)
    (prime : ∀ p ∈ primes, Nat.Prime p)
    (coprime : ∀ p ∈ primes, Nat.Coprime p 3)
    (a b : ↥primes → ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (inverse : ∀ p, Function.LeftInverse (b p) (a p))
    (A : ↥primes → GroundMap X X)
    (clear : ∀ p x, p.val • (a p x).val = (A p).pts x.val)
    {E D : Type} [Ring E] [StarRing E] [AddCommGroup D]
    (identify : E ≃+* ↥(geometricEndRing X)) (coord : X.Points ≃+ D)
    (dual : E → D → D) (polar : ↥primes → E) (classes : Setoid ↥primes)
    (moduli : ∀ p q, classes.r p q → metricMarkedIso X identify coord dual polar
      (fun i w => (b i (α w)).val) p q)
    {ι : Type} [Fintype ι] (solutions : ι → Type) [∀ i, Fintype (solutions i)]
    (limit : ι → ℕ) (localBound : ∀ i, Fintype.card (solutions i) ≤ limit i)
    (total : ∑ i, limit i ≤ C)
    (firstChart : Quotient classes ↪ Σ i, solutions i) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧ Nat.Prime p.val ∧ Nat.Prime q.val ∧
      firstChart (Quotient.mk classes p) = firstChart (Quotient.mk classes q) ∧
      ∃ f : X.Points ≃+ X.Points,
      (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
      ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
        f (σ • x.val) = σ • f x.val := by
  classical
  have bound : Fintype.card (Σ i, solutions i) ≤ C := by
    rw [Fintype.card_sigma]
    exact le_trans (Finset.sum_le_sum fun i _ => localBound i) total
  refine q11_marked_points_collision u C α primes count prime coprime a b inverse A
    clear bound (fun i => firstChart (Quotient.mk classes i)) ?_
  intro p q same
  have eq : Quotient.mk classes p = Quotient.mk classes q := firstChart.injective same
  have iso := moduli p q (Quotient.exact eq)
  obtain ⟨f, _, _, _, marked⟩ :=
    (metric_geometric_iso_iff X identify coord dual polar
      (fun i w => (b i (α w)).val) p q).mp iso
  exact ⟨f, marked⟩

end Q473Plus.Effect.RankTables
