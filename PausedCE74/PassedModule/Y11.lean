import Mathlib
import X11

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

open scoped PolarAutomorphism

variable {K : Type} [Field K] {X : AbelianVariety K}

def y11_polar_group {D : Type} (P : X.Points → D)
    (pull : (X.Points ≃+ X.Points) → D → D)
    (unit : ∀ y, pull (AddEquiv.refl X.Points) y = y)
    (comp : ∀ (g h : X.Points ≃+ X.Points) y,
      pull (g.trans h) y = pull g (pull h y)) : Subgroup (AddAut X.Points) where
  carrier := {g | g.toAddMonoidHom ∈ geometricEndRing X ∧
    g.symm.toAddMonoidHom ∈ geometricEndRing X ∧ ∀ v, pull g (P (g v)) = P v}
  one_mem' := ⟨(geometricEndRing X).one_mem, (geometricEndRing X).one_mem, fun v => unit (P v)⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨(geometricEndRing X).mul_mem hg.1 hh.1,
      (geometricEndRing X).mul_mem hh.2.1 hg.2.1, ?_⟩
    intro v
    change pull (h.trans g) (P (g (h v))) = P v
    rw [comp, hg.2.2, hh.2.2]
  inv_mem' := by
    intro g hg
    refine ⟨hg.2.1, hg.1, ?_⟩
    intro v
    change pull g.symm (P (g.symm v)) = P v
    have e : g.symm.trans g = AddEquiv.refl X.Points := by
      ext x
      exact g.apply_symm_apply x
    rw [← hg.2.2 (g.symm v), g.apply_symm_apply, ← comp, e, unit]

theorem y11_actual_polar_three (u C : ℕ) (hu : 0 < u)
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
        ∀ σ, (show AddAut X.Points from (conj σ f).trans f.symm) ∈ y11_polar_group (X := X) (fun v => coord ((identify (polar p)).val v)) pull unit pullComp ∧
          ∀ x : ↥(division X.Points 3), ((conj σ f).trans f.symm) x.val = x.val := by
  obtain ⟨p, q, ne, _, _, _, f, hf, hi, pol, marked, fixed⟩ :=
    w11_conjugate_preserves_source u C hu α primes count prime coprime a b inverse A
      clear identify coord dual polar classes moduli solutions limit localBound total
      firstChart ground dualInverse
  refine ⟨p, q, ne, f, hf, pol, marked, ?_⟩
  intro σ
  constructor
  · have inv : ((conj σ f).trans f.symm).symm = f.trans (conj σ f.symm) := by
      have e : (conj σ f).symm = conj σ f.symm := by
        apply AddEquiv.ext
        intro x
        apply (conj σ f).injective
        rw [AddEquiv.apply_symm_apply, act σ f, act σ f.symm, inv_smul_smul,
          f.apply_symm_apply, smul_inv_smul]
      change f.trans (conj σ f).symm = _
      rw [e]
    refine ⟨(geometricEndRing X).mul_mem hi (geom σ f hf), ?_, ?_⟩
    · change ((conj σ f).trans f.symm).symm.toAddMonoidHom ∈ geometricEndRing X
      rw [inv]
      exact (geometricEndRing X).mul_mem (geom σ f.symm hi) hf
    · intro v
      rw [pullComp, cov, pullGeom f hf, pullGeom f.symm hi, AddEquiv.trans_apply, act]
      exact (fixed σ).2.1 v
  · intro x
    rw [AddEquiv.trans_apply, act]
    exact (fixed σ).2.2 x

end Q473Plus.Effect.RankTables
