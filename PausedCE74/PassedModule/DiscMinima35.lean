import CopyMinima24
import DiscValuation35
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix
theorem weighted_copy_minima35 {n r k : ℕ} {d : Fin n → ℕ}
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
      ∀ {B L : Type} [Fintype L] (b₀ t : ℕ) (A C : Matrix (Fin r) (Fin r) V),
        C * A = (D : V) • (1 : Matrix (Fin r) (Fin r) V) →
        ∀ (F : L → Matrix (Fin r) (Fin r) V) (y : L → Fin r → V) (w : Fin r → V) (i : Fin r),
        IsUnit (w i) → (∑ l, F l *ᵥ y l) = (p : V)^b₀ • w →
        (∀ l s, ∃ c : V, ∀ j, (p : V)^t ∣ F l j s - c * w j) →
        ∀ (mult dims : B → ℕ) (index : (Σ j, Fin (mult j) × Fin (dims j)) ≃ Fin r),
        (∀ j, 2 ≤ mult j) → ∀ Z : L → Matrix (Fin r) (Fin r) V, (∀ l, Z l = A * F l * C) →
        (∀ l (s j : B), s ≠ j → ∀ a h v z, Z l (index ⟨s,a,v⟩) (index ⟨j,h,z⟩) = 0) →
        (∀ l j (a h : Fin (mult j)), a ≠ h → ∀ v z, Z l (index ⟨j,a,v⟩) (index ⟨j,h,z⟩) = 0) →
        (∀ l j (a h : Fin (mult j)) v z, Z l (index ⟨j,a,v⟩) (index ⟨j,a,z⟩) =
          Z l (index ⟨j,h,v⟩) (index ⟨j,h,z⟩)) →
        t ≤ 2 * Nat.log p D.natAbs + b₀ := by
  intro D V _ _ p inst hn hu total δ
  obtain ⟨localD, bound⟩ := weighted_copy_valuation35 ρ m hm P Q hPQ hQP act U VV inv
    b τ e x same p hn hu total
  refine ⟨localD, ?_⟩
  intro B L _ b₀ t A C ca F y w i hi hx along mult dims index hm₂ Z hZ off cross sameBlock
  obtain ⟨z,hz⟩ := localD
  have cleared : (z • C) * A = (p : V)^δ • (1 : Matrix (Fin r) (Fin r) V) := by
    change (p : V)^δ = (D : V) * z at hz
    rw [Matrix.smul_mul, ca, smul_smul, mul_comm z, ← hz]
  apply bound b₀ t
  refine copy_minima24 total (p : V) hn hu δ b₀ t A (z • C) cleared F y w i hi hx
    along mult dims index hm₂ (fun l => z • Z l) ?_ ?_ ?_ ?_
  · intro l
    rw [hZ, Matrix.mul_smul]
  · intro l s j h a q v u
    simp only [Matrix.smul_apply, off l s j h, smul_zero]
  · intro l j a q h v u
    simp only [Matrix.smul_apply, cross l j a q h, smul_zero]
  · intro l j a q v u
    exact congrArg (fun c : V => z • c) (sameBlock l j a q v u)

#print axioms weighted_copy_minima35
end Q473Plus.Effect.RankTables
