import RankSpan12
import Q473.ModelBridge.Coordinates
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

noncomputable def bettiRing12 {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (base : H ≃ₗ[ℤ] (Fin d → ℤ)) :
    R →+* Matrix (Fin d) (Fin d) ℂ := by
  have entry (A : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
      A.mulVec (Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have determined (A B : Matrix (Fin d) (Fin d) ℤ)
      (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by
    apply Matrix.ext
    intro i j
    exact (entry A i j).symm.trans
      ((congrFun (h (Pi.single j 1)) i).trans (entry B i j))
  let f : R →+* Matrix (Fin d) (Fin d) ℤ :=
    { matrixAction ρ base with
      map_one' := by
        have act (v : Fin d → ℤ) : (matrixAction ρ base 1).mulVec v =
            (1 : Matrix (Fin d) (Fin d) ℤ).mulVec v := by
          rw [Matrix.one_mulVec]
          simpa using matrixAction_mulVec ρ base 1 (base.symm v)
        exact determined _ _ act
      map_mul' := by
        intro x y
        have act (v : Fin d → ℤ) : (matrixAction ρ base (x*y)).mulVec v =
            (matrixAction ρ base x * matrixAction ρ base y).mulVec v := by
          obtain ⟨w,rfl⟩ := base.surjective v
          rw [← Matrix.mulVec_mulVec, matrixAction_mulVec, matrixAction_mulVec,
            matrixAction_mulVec, map_mul]
          rfl
        exact determined _ _ act }
  exact ((Int.castRingHom ℂ).mapMatrix).comp f

noncomputable def bettiAlgebra12 {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (base : H ≃ₗ[ℤ] (Fin d → ℤ)) :
    Subalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := by
  let f := bettiRing12 ρ base
  let W := Submodule.span ℂ (Set.range f)
  have unit : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ W :=
    Submodule.subset_span ⟨1,map_one f⟩
  have left (r : R) (y : Matrix (Fin d) (Fin d) ℂ)
      (hy : y ∈ Submodule.span ℂ (Set.range f)) : f r * y ∈ W := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,rfl⟩ := hy
      rw [← map_mul]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact W.smul_mem a hx
  refine { carrier := (W : Set _)
           zero_mem' := W.zero_mem
           add_mem' := fun hx hy => W.add_mem hx hy
           one_mem' := unit
           algebraMap_mem' := fun c => by
             rw [Algebra.algebraMap_eq_smul_one]
             exact W.smul_mem c unit
           mul_mem' := ?_ }
  intro x y hx hy
  change x ∈ Submodule.span ℂ (Set.range f) at hx
  change x * y ∈ W
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,rfl⟩ := hx
    exact left r y hy
  | zero => rw [zero_mul]; exact W.zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact W.add_mem hu hv
  | smul a u _ hu => rw [smul_mul_assoc]; exact W.smul_mem a hu

theorem bettiAlgebra12_span {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (base : H ≃ₗ[ℤ] (Fin d → ℤ)) :
    (bettiAlgebra12 ρ base).toSubmodule =
      Submodule.span ℂ (Set.range (fun z : R =>
        (matrixAction ρ base z).map (Int.castRingHom ℂ))) := by
  exact SetLike.ext fun _ => Iff.rfl

theorem rank_algebra12 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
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
    {R H₀ : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H₀]
    (ρ : R →+* Module.End ℤ H₀) (base : H₀ ≃ₗ[ℤ] (Fin d → ℤ))
    {h : ℕ} {D₀ : Fin h → ℕ} (g : ℕ)
    (U : ∀ l, Fin (D₀ l) → Fin (D₀ l) → Matrix (Fin d) (Fin d) ℂ)
    (μ : Fin h → ℕ) (geom : ∀ l, 2 ≤ μ l ∧ μ l ≤ 2*g)
    (mul : ∀ l j k q z, U l j k * U l q z = if k = q then U l j z else 0)
    (orth : ∀ l q, l ≠ q → ∀ j k s z, U l j k * U q s z = 0)
    (sumU : ∑ l, ∑ k, U l k k = 1)
    (diag : ∀ l k, (U l k k).trace = (μ l : ℂ))
    (mem : ∀ l j k, U l j k ∈ bettiAlgebra12 ρ base)
    (sp : ∀ z ∈ bettiAlgebra12 ρ base, ∃ coeff : (Σ l, Fin (D₀ l) × Fin (D₀ l)) → ℂ,
      z = ∑ q, coeff q • U q.1 q.2.1 q.2.2)
    (coeff : ∀ l, Fin (D l) → Fin (Module.finrank ℤ R) → F)
    (matrixUnits : ∀ l k, blockUnit e F l k k =
      P * (∑ j, coeff l k j • (matrixAction ρ base (Module.finBasis ℤ R j)).map
        (Int.castRingHom F)) * Q) :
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
  exact rank_span12 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD ι σ (bettiAlgebra12 ρ base) g U μ geom mul orth sumU diag mem sp
    ρ base (bettiAlgebra12_span ρ base) coeff matrixUnits
end Q473Plus.Lie.Nearby



