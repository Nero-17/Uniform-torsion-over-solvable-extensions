import X11
import CadFrameTateCongruence

open Q473.ITateProd Q473Plus.Cad

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

open scoped PolarAutomorphism

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem y03_polar_quotient_matrix (u C : ℕ) (hu : 0 < u)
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
    (cov : ∀ σ g y, pull (conj σ g) y = σ • pull g (σ⁻¹ • y))
    {g : ℕ} (frame : (Fin (2*g) → ZMod 3) ≃+ ↥(division X.Points 3))
    {J : Type} [DecidableEq J]
    (basis : tower ℤ 3 X.Points ≃+ (J → ℤ_[3])) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧
      ∃ (f : X.Points ≃+ X.Points) (hf : f.toAddMonoidHom ∈ geometricEndRing X),
        (∀ v, dual (identify.symm ⟨f.toAddMonoidHom, hf⟩)
          (coord ((identify (polar q)).val (f v))) = coord ((identify (polar p)).val v)) ∧
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ σ, (show AddAut X.Points from (conj σ f).trans f.symm) ∈ aut p ∧
          (∀ x : tower ℤ 3 X.Points,
            QuotientAddGroup.mk' (levelProjection ℤ 3 1 : tower ℤ 3 X.Points →+ _).ker
              (frameTowerAut2970 ((conj σ f).trans f.symm) x) =
            QuotientAddGroup.mk' (levelProjection ℤ 3 1 : tower ℤ 3 X.Points →+ _).ker x) ∧
          ∀ i j : J, (3 : ℤ_[3]) ∣
            basis (frameTowerAut2970 ((conj σ f).trans f.symm)
              (basis.symm (Pi.single j 1))) i - (Pi.single j (1 : ℤ_[3]) : J → ℤ_[3]) i := by
  obtain ⟨p,q,ne,f,hf,pol,marked,fixed⟩ :=
    x11_polar_subgroup_three u C hu α primes count prime coprime a b inverse A clear
      identify coord dual polar classes moduli solutions limit localBound total firstChart
      ground dualInverse aut pull mem pullComp pullGeom conj act geom cov
  refine ⟨p,q,ne,f,hf,pol,marked,?_⟩
  intro σ
  refine ⟨(fixed σ).1, ?_, ?_⟩
  · intro x
    apply sub_eq_zero.mp
    rw [← map_sub, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change ((conj σ f).trans f.symm) (x.val 1) - x.val 1 = 0
    apply sub_eq_zero.mpr
    exact (fixed σ).2 ⟨x.val 1, by
      simpa only [pow_one] using
        (show x.val 1 ∈ division X.Points ((3 : ℕ) ^ 1) from (levelProjection ℤ 3 1 x).property)⟩
  · intro i j
    obtain ⟨y, hy⟩ := frameTower_congruent_three2970 frame
      ((conj σ f).trans f.symm) (fun t => (fixed σ).2 (frame t))
      (basis.symm (Pi.single j 1))
    have eq := congrArg basis hy
    rw [map_sub, basis.apply_symm_apply, map_nsmul] at eq
    refine ⟨basis y i, ?_⟩
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] using
      congrFun eq i

end Q473Plus.Effect.RankTables
