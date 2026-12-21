import W03
import Y11

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open scoped PolarAutomorphism

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem polar_three_galois_difference (u C : ℕ) (hu : 0 < u)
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
        (dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)))
    (pull : (X.Points ≃+ X.Points) → D → D)
    (unit : ∀ y, pull (AddEquiv.refl X.Points) y = y)
    (pullComp : ∀ (g h : X.Points ≃+ X.Points) y,
      pull (g.trans h) y = pull g (pull h y))
    (pullGeom : ∀ (g : X.Points ≃+ X.Points) (hg : g.toAddMonoidHom ∈ geometricEndRing X),
      pull g = dual (identify.symm ⟨g.toAddMonoidHom, hg⟩))
    (geom : ∀ σ (g : X.Points ≃+ X.Points), g.toAddMonoidHom ∈ geometricEndRing X →
      (((w03Action X σ).symm.trans g).trans (w03Action X σ)).toAddMonoidHom ∈ geometricEndRing X)
    (cov : ∀ σ g y, pull (((w03Action X σ).symm.trans g).trans (w03Action X σ)) y = σ • pull g (σ⁻¹ • y)) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧
      ∃ (f : X.Points ≃+ X.Points) (hf : f.toAddMonoidHom ∈ geometricEndRing X),
        (∀ v, dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
          (coord ((identify (polar q)).val (f v))) = coord ((identify (polar p)).val v)) ∧
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ σ, (show AddAut X.Points from w03Difference X f σ) ∈ y11_polar_group (X := X) (fun v => coord ((identify (polar p)).val v)) pull unit pullComp ∧
          ∀ x : ↥(division X.Points 3), (w03Difference X f σ) x.val = x.val := by
  exact y11_actual_polar_three u C hu α primes count prime coprime a b inverse A clear
    identify coord dual polar classes moduli solutions limit localBound total firstChart
    ground dualInverse pull unit pullComp pullGeom
    (fun σ g => ((w03Action X σ).symm.trans g).trans (w03Action X σ))
    (fun _ _ _ => rfl) geom cov

end Q473Plus.Effect.RankTables
