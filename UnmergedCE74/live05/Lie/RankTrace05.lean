import RankQuot04
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem rank_trace05 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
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
    (A : Set (Matrix (Fin d) (Fin d) F))
    (units : ∀ l (k : Fin (D l)), blockUnit e F l k k ∈ A)
    {K : Type} [Field K] [CharZero K] (ι : F →+* K) (σ : ℂ →+* K)
    (E : Subalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    {h : ℕ} {D₀ : Fin h → ℕ} (g : ℕ)
    (U : ∀ l, Fin (D₀ l) → Fin (D₀ l) → Matrix (Fin d) (Fin d) ℂ)
    (μ : Fin h → ℕ) (geom : ∀ l, 2 ≤ μ l ∧ μ l ≤ 2*g)
    (mul : ∀ l j k q z, U l j k * U l q z = if k = q then U l j z else 0)
    (orth : ∀ l q, l ≠ q → ∀ j k s z, U l j k * U q s z = 0)
    (sumU : ∑ l, ∑ k, U l k k = 1)
    (diag : ∀ l k, (U l k k).trace = (μ l : ℂ))
    (mem : ∀ l j k, U l j k ∈ E)
    (sp : ∀ z ∈ E, ∃ coeff : (Σ l, Fin (D₀ l) × Fin (D₀ l)) → ℂ,
      z = ∑ q, coeff q • U q.1 q.2.1 q.2.2)
    (compare : ∀ z ∈ A, ι.mapMatrix z ∈
      Submodule.span K (σ.mapMatrix '' (E : Set (Matrix (Fin d) (Fin d) ℂ))))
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
  have nr : ∀ u v : Fin d → F, vecMulVec u v ∈ A → vecMulVec u v = 0 := by
    intro u v' huv
    have he : ι.mapMatrix (vecMulVec u v') = vecMulVec (ι ∘ u) (ι ∘ v') := by
      ext l q
      change ι (u l * v' q) = ι (u l) * ι (v' q)
      exact map_mul ι _ _
    have hs := compare _ huv
    rw [he] at hs
    have hz := Q473Plus.Lie.Primes.trace_marked_outer_ce74 σ g U μ geom mul orth
      sumU diag mem sp (ι ∘ u) (ι ∘ v') hs
    ext l q
    apply ι.injective
    change ι (u l * v' q) = ι 0
    rw [map_mul, map_zero]
    exact congrArg (fun X : Matrix (Fin d) (Fin d) K => X l q) hz
  exact rank_quot04 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD A units nr Z mark off cross same total β b n hn w i hi f hf
    π α t ker left right c order le comp v coord
end Q473Plus.Lie.Nearby
