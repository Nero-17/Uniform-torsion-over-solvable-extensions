import RankCopy50
open scoped TensorProduct
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge Q473.Variety Q473Plus.Lie.Primes
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem rank_corner_native13 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G M : Matrix I I V) (gram : G = Tᵀ * M * T) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (P Q : Matrix (Fin d) (Fin d) F)
    {B : Type} (m D : B → ℕ) (e : (Σ l, Fin (m l) × Fin (D l)) ≃ Fin d)
    (hm : ∀ l, 0 < m l) (hD : ∀ l, 0 < D l)
    {K : Type} [Field K] [CharZero K] (ι : F →+* K) (σ : ℂ →+* K)
    {h : ℕ} {D₀ μ : Fin h → ℕ} (g : ℕ)
    (C : ((Σ i, Fin (μ i) × Fin (D₀ i)) → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    {K₀ : Type} [Field K₀] {A : AbelianVariety K₀}
    (ng : NoGeometricCMFactor A) {gX t₀ s deg : Fin h → ℕ}
    (factors : ∀ i, FactorWitness A (gX i) (t₀ i) (s i) (deg i))
    (bound : ∀ i, gX i ≤ g)
    (copies : ∀ i, Fin (μ i) ≃ Fin (t₀ i) × Fin (s i))
    {R H₀ : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H₀]
    (ρ : R →+* Module.End ℤ H₀) (base : H₀ ≃ₗ[ℤ] (Fin d → ℤ))
    (splitMap : TensorProduct ℤ ℂ R →ₐ[ℂ] (∀ i, Matrix (Fin (D₀ i)) (Fin (D₀ i)) ℂ))
    (onto : Function.Surjective splitMap)
    (intertwine : let integralBasis := (Pi.basisFun ℤ (Fin d)).map base.symm
      ∀ z v, (LinearMap.toMatrix (integralBasis.baseChange ℂ) (integralBasis.baseChange ℂ)
        ((ρ z).baseChange ℂ)).mulVec (C v) =
        C (directBlock12 μ (splitMap (TensorProduct.tmul ℤ (1 : ℂ) z)) v))
    (localBasis : Module.Basis (Fin d) F (TensorProduct ℤ F H₀))
    (pEq : P = LinearMap.toMatrix (((Pi.basisFun ℤ (Fin d)).map base.symm).baseChange F)
      localBasis (LinearMap.id : Module.End F (TensorProduct ℤ F H₀)))
    (qEq : Q = LinearMap.toMatrix localBasis (((Pi.basisFun ℤ (Fin d)).map base.symm).baseChange F)
      (LinearMap.id : Module.End F (TensorProduct ℤ F H₀)))
    [Fintype B] [DecidableEq B]
    (E : ∀ l, Fin (D l) → Fin (D l) → Module.End V (Fin d → F))
    (first : ∀ l, Fin (D l))
    (mul : ∀ l i j k, E l i j * E l j k = E l i k)
    (diag : (∑ l, ∑ i, E l i i) = 1)
    (stable : ∀ l i j v, v ∈ columnLattice V y → E l i j v ∈ columnLattice V y)
    (seed : ∀ l, Fin (m l) → (Fin d → F))
    (span : ∀ l, Submodule.span V (Set.range (seed l)) =
      (columnLattice V y).map (E l (first l) (first l)))
    (columns : ∀ l k i, (fun j => Q j (e ⟨l,k,i⟩)) = E l i (first l) (seed l k))
    (δ : TensorProduct ℤ F R →ₐ[F] (∀ l, Matrix (Fin (D l)) (Fin (D l)) F))
    (surj : Function.Surjective δ)
    (action : ∀ z, LinearMap.toMatrix localBasis localBasis
        ((((Module.finBasis ℤ R).baseChange F).constr F
          (fun j => (ρ (Module.finBasis ℤ R j)).baseChange F)) z) =
        ∑ l, ∑ i, ∑ j, δ z l i j • blockUnit e F l i j) :
    let Z := fun X : S =>
      P * (X.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) * Q
    ∀
    (off : ∀ (l q : B), l ≠ q → ∀ k h u v X, Z X (e ⟨l,k,u⟩) (e ⟨q,h,v⟩) = 0)
    (cross : ∀ l (k h : Fin (m l)), k ≠ h → ∀ u v X, Z X (e ⟨l,k,u⟩) (e ⟨l,h,v⟩) = 0)
    (same : ∀ l (k h : Fin (m l)) u v X,
      Z X (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) = Z X (e ⟨l,h,u⟩) (e ⟨l,h,v⟩))
    {r : ℕ} [NeZero r] (total : ∀ q z : V, q ∣ z ∨ z ∣ q)
    (β : Fin r → V) (b n : ℕ) (hn : a + b < n)
    (w : Fin d → V) (i : Fin d) (hi : IsUnit (w i))
    (f : Fin r → Fin r → Mat d p) (hf : ∀ k l, f k l ∈ S)
    {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]
    (π α : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y)
    (t : Y →ₗ[ℤ_[p]] (Fin r → Fin d → ℤ_[p]))
    (ker : ∀ z, along (φ.comp (algebraMap ℤ_[p] O.V)) β ((p : V)^n) w z ↔
      ∃ y, π z = (p : ℤ_[p])^n • y)
    (left : ∀ z, t (π z) = (p : ℤ_[p])^n • z)
    (right : ∀ y, π (t y) = (p : ℤ_[p])^n • y)
    (c : ℕ) (order : Nat.card (Y ⧸ α.range) = p ^ c) (le : c ≤ b)
    (comp : ∀ z, act f z = t (α z))
    (v : Fin r → Fin d → ℤ_[p])
    (coord : ∀ k, flat (φ.comp (algebraMap ℤ_[p] O.V)) β v k = w k), False := by
  classical
  have inv : Q * P = 1 := by
    rw [pEq, qEq, ← LinearMap.toMatrix_comp]
    simp
  have mem (l : B) (k : Fin (m l)) : seed l k ∈ columnLattice V y := by
    have h : seed l k ∈ Submodule.span V (Set.range (seed l)) :=
      Submodule.subset_span ⟨k,rfl⟩
    rw [span] at h
    obtain ⟨v,hv,he⟩ := h
    rw [← he]
    exact stable _ _ _ v hv
  have corner (l : B) (i : Fin (D l)) (v : Fin d → F) (hv : v ∈ columnLattice V y) :
      E l (first l) i v ∈ Submodule.span V (Set.range (seed l)) := by
    rw [span]
    refine ⟨E l (first l) i v, stable _ _ _ _ hv, ?_⟩
    change (E l (first l) (first l) * E l (first l) i) v = _
    rw [mul]
  have resolve (v : Fin d → F) (_ : v ∈ columnLattice V y) :
      ∑ l, ∑ i, E l i (first l) (E l (first l) i v) = v := by
    calc
      _ = ∑ l, ∑ i, E l i i v := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro i _
        change (E l i (first l) * E l (first l) i) v = _
        rw [mul]
      _ = v := by
        have h := congrArg (fun f : Module.End V (Fin d → F) => f v) diag
        simpa only [LinearMap.sum_apply, Module.End.one_apply] using h
  exact rank_copy50 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv
    m D e hm hD ι σ g C ng factors bound copies ρ base splitMap onto intertwine
    localBasis pEq qEq (fun l i => E l i (first l)) (fun l i => E l (first l) i)
    seed mem (fun l i => stable l i (first l)) corner resolve columns δ surj action
end Q473Plus.Lie.Nearby
