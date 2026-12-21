import Mathlib
import W11

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

namespace PolarAutomorphism

scoped instance pointGroup (W : Type) [AddCommGroup W] : Group (AddAut W) where
  one := AddEquiv.refl W
  mul := fun g h => h.trans g
  one_mul := by
    intro g
    apply AddEquiv.ext
    intro x
    rfl
  mul_one := by
    intro g
    apply AddEquiv.ext
    intro x
    rfl
  mul_assoc := by
    intro g h k
    apply AddEquiv.ext
    intro x
    rfl
  inv := fun g => g.symm
  inv_mul_cancel := by
    intro g
    apply AddEquiv.ext
    intro x
    exact g.symm_apply_apply x

end PolarAutomorphism

open scoped PolarAutomorphism

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem x11_polar_subgroup_three (u C : ℕ) (hu : 0 < u)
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
    (aut : ↥primes → Subgroup (AddAut X.Points))
    (pull : (X.Points ≃+ X.Points) → D → D)
    (mem : ∀ i (g : X.Points ≃+ X.Points), g.toAddMonoidHom ∈ geometricEndRing X →
      (∀ v, pull g (coord ((identify (polar i)).val (g v))) =
        coord ((identify (polar i)).val v)) → (show AddAut X.Points from g) ∈ aut i)
    (pullComp : ∀ (g h : X.Points ≃+ X.Points) y,
      pull (g.trans h) y = pull g (pull h y))
    (pullGeom : ∀ (g : X.Points ≃+ X.Points) (hg : g.toAddMonoidHom ∈ geometricEndRing X),
      pull g = dual (identify.symm ⟨g.toAddMonoidHom, hg⟩))
    (conj : Field.absoluteGaloisGroup K → (X.Points ≃+ X.Points) → (X.Points ≃+ X.Points))
    (act : ∀ σ g v, conj σ g v = σ • g (σ⁻¹ • v))
    (geom : ∀ σ (g : X.Points ≃+ X.Points), g.toAddMonoidHom ∈ geometricEndRing X →
      (conj σ g).toAddMonoidHom ∈ geometricEndRing X)
    (cov : ∀ σ g y, pull (conj σ g) y = σ • pull g (σ⁻¹ • y)) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧
      ∃ (f : X.Points ≃+ X.Points) (hf : f.toAddMonoidHom ∈ geometricEndRing X),
        (∀ v, dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
          (coord ((identify (polar q)).val (f v))) = coord ((identify (polar p)).val v)) ∧
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ σ, (show AddAut X.Points from (conj σ f).trans f.symm) ∈ aut p ∧
          ∀ x : ↥(division X.Points 3), ((conj σ f).trans f.symm) x.val = x.val := by
  obtain ⟨p, q, ne, _, _, _, f, hf, hi, pol, marked, fixed⟩ :=
    w11_conjugate_preserves_source u C hu α primes count prime coprime a b inverse A
      clear identify coord dual polar classes moduli solutions limit localBound total
      firstChart ground dualInverse
  refine ⟨p, q, ne, f, hf, pol, marked, ?_⟩
  intro σ
  constructor
  · refine mem p ((conj σ f).trans f.symm) ?_ ?_
    · exact (geometricEndRing X).mul_mem hi (geom σ f hf)
    · intro v
      rw [pullComp, pullGeom f.symm hi, cov, pullGeom f hf, AddEquiv.trans_apply, act]
      exact (fixed σ).2.1 v
  · intro x
    rw [AddEquiv.trans_apply, act]
    exact (fixed σ).2.2 x

theorem x11_faithful_points {W : Type} [AddCommGroup W]
    (G : Subgroup (AddAut W)) (a b : G) (same : ∀ x, a.val x = b.val x) : a = b :=
  Subtype.ext (AddEquiv.ext same)

end Q473Plus.Effect.RankTables
