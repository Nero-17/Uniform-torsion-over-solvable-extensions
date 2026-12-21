import R11
import R03

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem u11_polar_collision_three (u C : ℕ) (hu : 0 < u)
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
      ∃ (f : X.Points ≃+ X.Points) (hf : f.toAddMonoidHom ∈ geometricEndRing X),
        f.symm.toAddMonoidHom ∈ geometricEndRing X ∧
        (∀ v, dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
          (coord ((identify (polar q)).val (f v))) = coord ((identify (polar p)).val v)) ∧
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points 3)),
          f.symm (σ • f (σ⁻¹ • x.val)) = x.val := by
  obtain ⟨p, q, ne, pp, pq, same, _⟩ :=
    r11_chart_collision u C α primes count prime coprime a b inverse A clear
      identify coord dual polar classes moduli solutions limit localBound total firstChart
  have eq : Quotient.mk classes p = Quotient.mk classes q := firstChart.injective same
  have iso := moduli p q (Quotient.exact eq)
  obtain ⟨f, hf, hi, hpolar, marked⟩ :=
    (metric_geometric_iso_iff X identify coord dual polar
      (fun i w => (b i (α w)).val) p q).mp iso
  refine ⟨p, q, ne, pp, pq, same, f, hf, hi, hpolar, marked, ?_⟩
  intro σ x
  have hx : (3 ^ u) • x.val = 0 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    rw [hv, pow_succ, mul_smul, x.property, smul_zero]
  exact q03_conjugate_difference_level_identity u α (a p) (b p) (a q) (b q)
    (inverse p) (inverse q) (A p) (A q) p.val q.val (coprime _ p.property)
    (coprime _ q.property) (clear p) (clear q) f marked σ ⟨x.val, hx⟩

end Q473Plus.Effect.RankTables
