import RankMarked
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

theorem rank_quot04 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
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
    (norank : ∀ u v : Fin d → F, vecMulVec u v ∈ A → vecMulVec u v = 0)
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
  refine rank_marked_actual O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD A units norank Z mark off cross same total β b n hn w i hi f hf ?_ ?_
  · intro z
    exact (ker _).mpr ⟨α z, by rw [comp, right]⟩
  · obtain ⟨u,hu⟩ := (ker v).mp ⟨1,fun k => by rw [coord k,mul_one,sub_self]; exact dvd_zero _⟩
    have hpn : (p : ℤ_[p]) ^ n ≠ 0 := by
      apply pow_ne_zero
      intro hz
      apply hp
      simpa using congrArg (φ.comp (algebraMap ℤ_[p] O.V)) hz
    have tv : t u = v := by
      have he : (p : ℤ_[p]) ^ n • t u = (p : ℤ_[p]) ^ n • v := by
        rw [← map_smul, ← hu, left]
      funext l k
      exact mul_left_cancel₀ hpn (congrFun (congrFun he l) k)
    obtain ⟨z,hz⟩ := coker_degree_lift α p c b order le u
    refine ⟨z,?_⟩
    rw [comp,hz,map_smul,tv,← coord i]
    have lift : ∀ z : Fin r → Fin d → ℤ_[p],
        flat (φ.comp (algebraMap ℤ_[p] O.V)) β ((p : ℤ_[p])^b • z) i =
        (p : V)^b * flat (φ.comp (algebraMap ℤ_[p] O.V)) β z i := by
      intro z'
      unfold flat
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
      <;> ring
    rw [lift,sub_self]
    exact dvd_zero _
end Q473Plus.Lie.Nearby
