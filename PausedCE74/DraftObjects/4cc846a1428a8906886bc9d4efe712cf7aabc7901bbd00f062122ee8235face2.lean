import DiscCopyBound24
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem disc_local_factor35 {V : Type} [CommRing V] [IsDomain V]
    {p : ℕ} [Fact p.Prime] (D : ℤ) (nz : D ≠ 0)
    (hu : ¬ IsUnit (p : V)) (total : ∀ x y : V, x ∣ y ∨ y ∣ x) :
    let δ := padicValNat p D.natAbs
    (p : ℤ)^δ ∣ D ∧ (∃ u : Vˣ, (D : V) = (p : V)^δ * ↑u) ∧
      (D : V) ∣ (p : V)^δ := by
  intro δ
  have hδ : δ = multiplicity p D.natAbs := by
    change padicValNat p D.natAbs = _
    simp [padicValNat, (Fact.out : p.Prime).ne_one, (Fact.out : p.Prime).one_lt, (Fact.out : p.Prime).ne_zero, Int.natAbs_ne_zero.mpr nz, nz]
  have hd : (p : ℤ)^δ ∣ D := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow, Int.natAbs_natCast, hδ]
    apply pow_multiplicity_dvd
  refine ⟨hd, ?_⟩
  obtain ⟨z, hz⟩ := hd
  have hnp : ¬ p ∣ z.natAbs := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) (Int.natAbs_ne_zero.mpr nz)
    change p^(δ+1) ∣ D.natAbs
    rw [pow_succ, hz, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact mul_dvd_mul_left _ h
  have hc : IsCoprime (p : ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnp
  have hv : IsCoprime (p : V) (z : V) := by
    simpa using hc.map (Int.castRingHom V)
  have hzunit : IsUnit (z : V) := by
    rcases total (p : V) (z : V) with h | h
    · exact (hu (hv.isUnit_of_dvd h)).elim
    · exact hv.symm.isUnit_of_dvd h
  obtain ⟨u, eu⟩ := hzunit
  have eq : (D : V) = (p : V)^δ * ↑u := by rw [hz, eu, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  refine ⟨⟨u, eq⟩, ↑u⁻¹, ?_⟩
  rw [eq, mul_assoc]; simp

theorem weighted_copy_valuation35 {n r k : ℕ} {d : Fin n → ℕ}
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix (Fin r) (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (u : Fin (m j)) (k : Fin (d j)) (a : Fin r),
      (ρ x * P) a ⟨j,u,k⟩ = ∑ l, P a ⟨j,u,l⟩ * x j l k)
    (U VV : Matrix (Fin r) (Fin r) ℂ) (inv : VV * U = 1)
    (b : Module.Basis (Fin k) ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    {R H : Type} [Ring R] [AddCommGroup H]
    (τ : R →+* Module.End ℤ H) (e : H ≃ₗ[ℤ] (Fin r → ℤ)) (x : Fin k → R)
    (same : ∀ i, (Int.castRingHom ℂ).mapMatrix (matrixAction τ e (x i)) =
      U * ρ (b i) * VV) :
    let D := (integralTraceGram12 (fun i => matrixAction τ e (x i))).det
    ∀ {V : Type} [CommRing V] [IsDomain V] (p : ℕ) [Fact p.Prime],
      (p : V) ≠ 0 → ¬ IsUnit (p : V) → (∀ x y : V, x ∣ y ∨ y ∣ x) →
      let δ := padicValNat p D.natAbs
      (D : V) ∣ (p : V)^δ ∧
      ∀ b₀ t : ℕ, (p : V)^(t+b₀) ∣ (p : V)^(2*δ+2*b₀) →
        t ≤ 2 * Nat.log p D.natAbs + b₀ := by
  intro D V _ _ p inst hn hu total δ
  have nz := weighted_int12 ρ m hm P Q hPQ hQP act U VV inv b τ e x same
  obtain ⟨hd, _, localD⟩ := disc_local_factor35 D nz hu total
  exact ⟨localD, fun b₀ t ret => weighted_copy_bound24 ρ m hm P Q hPQ hQP act U VV inv
    b τ e x same p inst.out hn hu δ b₀ t hd ret⟩

#print axioms weighted_copy_valuation35
end Q473Plus.Effect.RankTables

