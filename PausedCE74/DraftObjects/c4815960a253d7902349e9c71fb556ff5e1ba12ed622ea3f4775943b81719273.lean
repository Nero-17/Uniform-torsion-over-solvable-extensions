import U11
import CadFrameTateCongruence

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473.ITateProd Q473Plus.Cad

variable {K : Type} [Field K] {X : AbelianVariety K}

noncomputable def w03Action (X : AbelianVariety K) (σ : Field.absoluteGaloisGroup K) :
    X.Points ≃+ X.Points where
  toFun x := σ • x
  invFun x := σ⁻¹ • x
  left_inv x := inv_smul_smul σ x
  right_inv x := smul_inv_smul σ x
  map_add' x y := smul_add σ x y

noncomputable def w03Difference (X : AbelianVariety K) (f : X.Points ≃+ X.Points)
    (σ : Field.absoluteGaloisGroup K) : X.Points ≃+ X.Points :=
  (((w03Action X σ).symm.trans f).trans (w03Action X σ)).trans f.symm

theorem w03_collision_matrix (u C : ℕ) (hu : 0 < u)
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
    {g : ℕ} (frame : (Fin (2*g) → ZMod 3) ≃+ ↥(division X.Points 3))
    {J : Type} [DecidableEq J]
    (basis : tower ℤ 3 X.Points ≃+ (J → ℤ_[3])) :
    ∃ p q : ↥primes, p.val ≠ q.val ∧
      firstChart (Quotient.mk classes p) = firstChart (Quotient.mk classes q) ∧
      ∃ f : X.Points ≃+ X.Points,
        (∀ w, f (b p (α w)).val = (b q (α w)).val) ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          (∀ x : tower ℤ 3 X.Points,
            (frameTowerAut2970 (w03Difference X f σ) x : tower ℤ 3 X.Points) - x ∈
              (levelProjection ℤ 3 1).ker) ∧
          ∀ i j : J, (3 : ℤ_[3]) ∣
            basis (frameTowerAut2970 (w03Difference X f σ)
              (basis.symm (Pi.single j 1))) i - (Pi.single j (1 : ℤ_[3]) : J → ℤ_[3]) i := by
  obtain ⟨p,q,ne,_,_,same,f,_,_,_,marked,fixed⟩ :=
    u11_polar_collision_three u C hu α primes count prime coprime a b inverse A clear
      identify coord dual polar classes moduli solutions limit localBound total firstChart
  refine ⟨p,q,ne,same,f,marked,?_⟩
  intro σ
  have trivialThree : ∀ t : ↥(division X.Points 3),
      w03Difference X f σ t.val = t.val := fixed σ
  constructor
  · intro x
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change w03Difference X f σ (x.val 1) - x.val 1 = 0
    apply sub_eq_zero.mpr
    exact trivialThree ⟨x.val 1, by
      simpa only [pow_one] using
        (show ((3 : ℕ) ^ 1) • x.val 1 = 0 from (levelProjection ℤ 3 1 x).property)⟩
  · intro i j
    obtain ⟨y, hy⟩ := frameTower_congruent_three2970 frame
      (w03Difference X f σ) (fun t => trivialThree (frame t))
      (basis.symm (Pi.single j 1))
    have eq := congrArg basis hy
    rw [map_sub, basis.apply_symm_apply, map_nsmul] at eq
    refine ⟨basis y i, ?_⟩
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] using
      congrFun eq i

theorem w03_equivariant_iff_difference_one (f : X.Points ≃+ X.Points) :
    (∀ (σ : Field.absoluteGaloisGroup K) (x : X.Points), f (σ • x) = σ • f x) ↔
    ∀ σ : Field.absoluteGaloisGroup K, w03Difference X f σ = AddEquiv.refl X.Points := by
  constructor
  · intro eq σ
    apply AddEquiv.ext
    intro x
    change f.symm (σ • f (σ⁻¹ • x)) = x
    rw [← eq σ, smul_inv_smul, f.symm_apply_apply]
  · intro one σ x
    have h := congrArg (fun a : X.Points ≃+ X.Points => a (σ • x)) (one σ)
    change f.symm (σ • f (σ⁻¹ • (σ • x))) = σ • x at h
    rw [inv_smul_smul] at h
    exact (congrArg f h.symm).trans (f.apply_symm_apply _)

end Q473Plus.Effect.RankTables
