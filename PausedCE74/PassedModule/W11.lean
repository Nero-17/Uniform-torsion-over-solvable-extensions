import U11

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem w11_conjugate_preserves_source (u C : ℕ) (hu : 0 < u)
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
    (firstChart : Quotient classes ↪ Σ i, solutions i)
    [MulAction (Field.absoluteGaloisGroup K) D]
    (ground : ∀ i (σ : Field.absoluteGaloisGroup K) v,
      coord ((identify (polar i)).val (σ • v)) = σ • coord ((identify (polar i)).val v))
    (dualInverse : ∀ (f : X.Points ≃+ X.Points)
      (hf : f.toAddMonoidHom ∈ geometricEndRing X)
      (hi : f.symm.toAddMonoidHom ∈ geometricEndRing X),
      Function.LeftInverse (dual (identify.symm ⟨f.symm.toAddMonoidHom, hi⟩))
        (dual (identify.symm ⟨f.toAddMonoidHom, hf⟩))) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧ Nat.Prime p.val ∧ Nat.Prime q.val ∧
      firstChart (Quotient.mk classes p) = firstChart (Quotient.mk classes q) ∧
      ∃ (f : X.Points ≃+ X.Points) (hf : f.toAddMonoidHom ∈ geometricEndRing X),
        ∃ hi : f.symm.toAddMonoidHom ∈ geometricEndRing X,
        (∀ v, dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
          (coord ((identify (polar q)).val (f v))) = coord ((identify (polar p)).val v)) ∧
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          (∀ v, σ • dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
            (σ⁻¹ • coord ((identify (polar q)).val (σ • f (σ⁻¹ • v)))) =
            coord ((identify (polar p)).val v)) ∧
          (∀ v, σ • dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
            (σ⁻¹ • dual (identify.symm ⟨f.symm.toAddMonoidHom, hi⟩)
              (coord ((identify (polar p)).val (f.symm (σ • f (σ⁻¹ • v)))))) =
            coord ((identify (polar p)).val v)) ∧
          ∀ x : ↥(division X.Points 3), f.symm (σ • f (σ⁻¹ • x.val)) = x.val := by
  obtain ⟨p, q, ne, pp, pq, same, f, hf, hi, pol, marked, fixed⟩ :=
    u11_polar_collision_three u C hu α primes count prime coprime a b inverse A clear
      identify coord dual polar classes moduli solutions limit localBound total firstChart
  refine ⟨p, q, ne, pp, pq, same, f, hf, hi, pol, marked, ?_⟩
  intro σ
  have conjPol (v : X.Points) :
      σ • dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
        (σ⁻¹ • coord ((identify (polar q)).val (σ • f (σ⁻¹ • v)))) =
        coord ((identify (polar p)).val v) := by
    rw [ground q σ, inv_smul_smul, pol, ground p σ⁻¹, smul_inv_smul]
  refine ⟨conjPol, ?_, fixed σ⟩
  intro v
  rw [← pol (f.symm (σ • f (σ⁻¹ • v))), f.apply_symm_apply, dualInverse f hf hi _]
  exact conjPol v

end Q473Plus.Effect.RankTables
