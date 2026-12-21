import RankSplit50
import RankLocal38
import RankIntertwine38
import RankActual24
import FactorCompat24
import RankSpan12
import TraceUnits12
import FactorRange12
import FactorSpan13
import Q473.ModelBridge.Coordinates
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
open scoped TensorProduct
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge Q473.Variety Q473Plus.Lie.Primes
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem rank_copy50 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G M : Matrix I I V) (gram : G = Tᵀ * M * T) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (P Q : Matrix (Fin d) (Fin d) F) (inv : Q * P = 1)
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
    (copyMap : ∀ l, Fin (D l) → (Fin d → F) →ₗ[V] (Fin d → F))
    (pull : ∀ l, Fin (D l) → (Fin d → F) →ₗ[V] (Fin d → F))
    (seed : ∀ l, Fin (m l) → (Fin d → F))
    (seed_mem : ∀ l k, seed l k ∈ columnLattice V y)
    (preserve : ∀ l i v, v ∈ columnLattice V y → copyMap l i v ∈ columnLattice V y)
    (corner : ∀ l i v, v ∈ columnLattice V y →
      pull l i v ∈ Submodule.span V (Set.range (seed l)))
    (resolve : ∀ v ∈ columnLattice V y, ∑ l, ∑ i, copyMap l i (pull l i v) = v)
    (columns : ∀ l k i, (fun j => Q j (e ⟨l,k,i⟩)) = copyMap l i (seed l k))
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
  have basis : columnLattice V y = Submodule.span V (Set.range (fun j => fun i => Q i j)) := by
    apply le_antisymm
    · intro v hv
      rw [← resolve v hv]
      refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun i _ => ?_
      have incl : Submodule.span V (Set.range (seed l)) ≤
          (Submodule.span V (Set.range (fun j => fun i => Q i j))).comap (copyMap l i) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        change copyMap l i (seed l k) ∈ Submodule.span V (Set.range (fun j => fun i => Q i j))
        exact Submodule.subset_span ⟨e ⟨l,k,i⟩, columns l k i⟩
      exact incl (corner l i v hv)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      obtain ⟨⟨l,k,i⟩,rfl⟩ := e.surjective j
      change (fun j => Q j (e ⟨l,k,i⟩)) ∈ columnLattice V y
      rw [columns l k i]
      exact preserve l i _ (seed_mem l k)
  exact rank_split50 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD ι σ g C ng factors bound copies ρ base splitMap onto intertwine
    localBasis pEq qEq δ surj action
end Q473Plus.Lie.Nearby
