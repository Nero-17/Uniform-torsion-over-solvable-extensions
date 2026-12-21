import RankImage12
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

theorem rank_span12 (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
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
    {A : Type} [Ring A] [Algebra ℂ A] (ψ : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {h : ℕ} {D₀ : Fin h → ℕ} (g : ℕ)
    (U : ∀ l, Fin (D₀ l) → Fin (D₀ l) → Matrix (Fin d) (Fin d) ℂ)
    (μ : Fin h → ℕ) (geom : ∀ l, 2 ≤ μ l ∧ μ l ≤ 2*g)
    (mul : ∀ l j k q z, U l j k * U l q z = if k = q then U l j z else 0)
    (orth : ∀ l q, l ≠ q → ∀ j k s z, U l j k * U q s z = 0)
    (sumU : ∑ l, ∑ k, U l k k = 1)
    (diag : ∀ l k, (U l k k).trace = (μ l : ℂ))
    (mem : ∀ l j k, U l j k ∈ ψ.range)
    (sp : ∀ z ∈ ψ.range, ∃ coeff : (Σ l, Fin (D₀ l) × Fin (D₀ l)) → ℂ,
      z = ∑ q, coeff q • U q.1 q.2.1 q.2.2)
    {R H₀ : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H₀]
    (ρ : R →+* Module.End ℤ H₀) (base : H₀ ≃ₗ[ℤ] (Fin d → ℤ))
    (splitMap : (ℂ ⊗[ℤ] R) →ₐ[ℂ] A) (onto : Function.Surjective splitMap)
    (compat : ∀ z : R, ψ (splitMap ((1 : ℂ) ⊗ₜ[ℤ] z)) =
      (matrixAction ρ base z).map (Int.castRingHom ℂ))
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
  let ψ : R →+ Matrix (Fin d) (Fin d) ℂ :=
    ((Int.castRingHom ℂ).mapMatrix).toAddMonoidHom.comp (matrixAction ρ base)
  have spanEq : Submodule.span ℂ (Set.range ψ) =
      Submodule.span ℂ (Set.range (fun l => ψ (Module.finBasis ℤ R l))) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨z,rfl⟩
      obtain ⟨c,hc⟩ := finBasis_generates R z
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
    · apply Submodule.span_mono
      rintro _ ⟨l,rfl⟩
      exact Set.mem_range_self (Module.finBasis ℤ R l)
  exact rank_image12 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD ι σ E g U μ geom mul orth sumU diag mem sp ρ base
    (image.trans spanEq) coeff matrixUnits
end Q473Plus.Lie.Nearby
  exact rank_span12 O S φ hp nonunit T G M gram hd x y hx hint one P Q inv basis
    m D e hm hD ι σ ψ.range g U μ geom mul orth sumU diag mem sp ρ base
    (Q473Plus.Lie.Primes.factorRange_integralSpan13 splitMap onto ψ
      (fun z => (matrixAction ρ base z).map (Int.castRingHom ℂ)) compat) coeff matrixUnits

end Q473Plus.Lie.Nearby
