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

theorem rank_local38 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G M : Matrix I I V) (gram : G = Tᵀ * M * T) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (P Q : Matrix (Fin d) (Fin d) F) (inv : Q * P = 1)
    (basis : columnLattice V y = Submodule.span V (Set.range (fun j => fun i => Q i j)))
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
    (member : ∀ l k, blockUnit e F l k k ∈ Set.range (fun z =>
      LinearMap.toMatrix localBasis localBasis
        ((((Module.finBasis ℤ R).baseChange F).constr F
          (fun j => (ρ (Module.finBasis ℤ R j)).baseChange F)) z))) :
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
  letI : CharZero F := ⟨by
    intro i j h
    exact Nat.cast_injective (R := K) (by simpa using congrArg ι h)⟩
  let b := (Pi.basisFun ℤ (Fin d)).map base.symm
  let u := fun j => ρ (Module.finBasis ℤ R j)
  let r := ((Module.finBasis ℤ R).baseChange F).constr F (fun j => (u j).baseChange F)
  let addInclusion : H₀ →+ (F ⊗[ℤ] H₀) :=
    { toFun := fun x => (1 : F) ⊗ₜ[ℤ] x
      map_zero' := by simp
      map_add' := fun x y => TensorProduct.tmul_add _ _ _ }
  have data := fieldCover12 r ((Module.finBasis ℤ R).baseChange F)
    (b.baseChange F) localBasis
    (fun j => matrixAction ρ base (Module.finBasis ℤ R j))
    (by
      intro j
      dsimp only [r]
      rw [Module.Basis.constr_basis, ← factorIntegral24 ρ base]
      exact fieldOrig_matrix12 b (b.baseChange F) addInclusion.toIntLinearMap
        (by intro i; change (1 : F) ⊗ₜ[ℤ] b i = _; rw [Module.Basis.baseChange_apply])
        (u j) ((u j).baseChange F)
        (by
          intro x
          change ((u j).baseChange F) ((1 : F) ⊗ₜ[ℤ] x) = (1 : F) ⊗ₜ[ℤ] (u j x)
          rw [LinearMap.baseChange_tmul]))
    (factorRep12 C).range
    (fun j => ⟨splitMap ((1 : ℂ) ⊗ₜ[ℤ] (Module.finBasis ℤ R j)),
      factorCompat24 ρ base C splitMap intertwine (Module.finBasis ℤ R j)⟩)
  refine rank_intertwine38 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD ι σ g C ng factors bound copies ρ base splitMap onto intertwine ?_
  intro l k
  obtain ⟨c,hc⟩ := data.2.1 _ (member l k)
  have expand : Q * blockUnit e F l k k * P =
      ∑ j, c j • (matrixAction ρ base (Module.finBasis ℤ R j)).map (Int.castRingHom F) := by
    rw [pEq, qEq]
    exact hc
  have reverse : P * Q = 1 := mul_eq_one_comm.mp inv
  have hz := congrArg (fun M => P * M * Q) expand
  change P * (Q * blockUnit e F l k k * P) * Q = _ at hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reverse, Matrix.one_mul,
      Matrix.mul_assoc, reverse, Matrix.mul_one] at hz
  rw [hz, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
end Q473Plus.Lie.Nearby
