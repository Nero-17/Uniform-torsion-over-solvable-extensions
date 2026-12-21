import RankBasis08
import TraceFactor06
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge Q473.Variety
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem rank_frame09 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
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
    (E : Subalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    {h : ℕ} {D₀ : Fin h → ℕ}
    (U : ∀ l, Fin (D₀ l) → Fin (D₀ l) → Matrix (Fin d) (Fin d) ℂ)
    {K₀ : Type} [Field K₀] {X₀ : AbelianVariety K₀} (noCM : NoGeometricCMFactor X₀)
    {gx mult schur deg : Fin h → ℕ}
    (fac : ∀ l, FactorWitness X₀ (gx l) (mult l) (schur l) (deg l))
    (positive : ∀ l, 0 < D₀ l)
    (mul : ∀ l j k q z, U l j k * U l q z = if k = q then U l j z else 0)
    (orth : ∀ l q, l ≠ q → ∀ j k s z, U l j k * U q s z = 0)
    (sumU : ∑ l, ∑ k, U l k k = 1)
    (diag : ∀ l k, (U l k k).trace = ((mult l * schur l : ℕ) : ℂ))
    (mem : ∀ l j k, U l j k ∈ E)
    (sp : ∀ z ∈ E, ∃ coeff : (Σ l, Fin (D₀ l) × Fin (D₀ l)) → ℂ,
      z = ∑ q, coeff q • U q.1 q.2.1 q.2.2)
    {J : Type} [Fintype J] (H : J → Matrix (Fin d) (Fin d) ℤ)
    (betti : ∀ l, (H l).map (Int.castRingHom ℂ) ∈ E)
    (coeff : ∀ l, Fin (D l) → J → F)
    (matrixUnits : ∀ l k, blockUnit e F l k k =
      P * (∑ j, coeff l k j • (H j).map (Int.castRingHom F)) * Q)
    (Z : S → Matrix (Fin d) (Fin d) F)
    (mark : ∀ X : S, Z X =
      P * (X.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) * Q)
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
    (coord : ∀ k, flat (φ.comp (algebraMap ℤ_[p] O.V)) β v k = w k) : False := by
  let A : Set (Matrix (Fin d) (Fin d) F) :=
    Set.range (fun weights : J → F =>
      P * (∑ j, weights j • (H j).map (Int.castRingHom F)) * Q)
  have units : ∀ l (k : Fin (D l)), blockUnit e F l k k ∈ A :=
    fun l k => ⟨coeff l k,(matrixUnits l k).symm⟩
  have loc : ∀ z ∈ A, ∃ weights : J → F,
      Q * z * P = ∑ j, weights j • (H j).map (Int.castRingHom F) := by
    rintro z ⟨weights,rfl⟩
    refine ⟨weights,?_⟩
    simp only [← Matrix.mul_assoc, inv, one_mul]
    rw [Matrix.mul_assoc, inv, mul_one]
  have nr : ∀ u v : Fin d → F, vecMulVec u v ∈ A → vecMulVec u v = 0 := by
    intro u v' huv
    obtain ⟨coeff,he⟩ := loc _ huv
    have hs : ι.mapMatrix (Q * vecMulVec u v' * P) ∈
        Submodule.span K (σ.mapMatrix '' (E : Set (Matrix (Fin d) (Fin d) ℂ))) := by
      rw [he,map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      have eq : ι.mapMatrix (coeff l • (H l).map (Int.castRingHom F)) =
          ι (coeff l) • σ.mapMatrix ((H l).map (Int.castRingHom ℂ)) := by
        ext k q
        change ι (coeff l * ((H l k q : ℤ) : F)) =
          ι (coeff l) * σ (((H l k q : ℤ) : ℂ))
        rw [map_mul,map_intCast,map_intCast]
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,betti l,rfl⟩)
    have outer : ι.mapMatrix (Q * vecMulVec u v' * P) =
        vecMulVec (ι ∘ (Q *ᵥ u)) (ι ∘ (v' ᵥ* P)) := by
      rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
      ext k q
      exact map_mul ι _ _
    rw [outer] at hs
    have hz := Q473Plus.Lie.Primes.trace_factor_outer_ce74 σ noCM fac positive U mul orth
      sumU diag mem sp (ι ∘ (Q *ᵥ u)) (ι ∘ (v' ᵥ* P)) hs
    rw [← outer] at hz
    have hzero : Q * vecMulVec u v' * P = 0 := by
      ext l q
      apply ι.injective
      rw [Matrix.zero_apply,map_zero]
      exact congrArg (fun X : Matrix (Fin d) (Fin d) K => X l q) hz
    have back := congrArg (fun X : Matrix (Fin d) (Fin d) F => P * X * Q) hzero
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp inv,
      one_mul,Matrix.mul_assoc,mul_eq_one_comm.mp inv,mul_one,mul_zero,zero_mul] at back
    exact back
  exact rank_quot04 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD A units nr Z mark off cross same total β b n hn w i hi f hf
    π α t ker left right c order le comp v coord
end Q473Plus.Lie.Nearby

