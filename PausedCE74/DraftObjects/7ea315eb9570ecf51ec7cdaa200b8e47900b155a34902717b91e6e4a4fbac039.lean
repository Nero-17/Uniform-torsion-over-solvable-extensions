import NearbySand52
import DiscMinima35
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem nearby_bound66 {n r k : ℕ} {d : Fin n → ℕ}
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
      U * ρ (b i) * VV)
    {p s t C₀ : ℕ} [Fact p.Prime]
    {O V : Type} [CommRing O] [Algebra ℤ_[p] O] [CommRing V] [IsDomain V]
    (φ : O →+* V) (hp : (p : V) ≠ 0) (hu : ¬ IsUnit (p : V))
    (cmp : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (total : ∀ a b : O, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : O, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin s) ℤ_[p] O)
    (w : Fin r → O) (i : Fin r) (hi : w i = 1)
    (N : AddSubgroup (Fin s → Fin r → ZMod (p^t)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : O, (fun j k =>
      PadicInt.toZModPow (p := p) t (β.equivFun (a * w k) j)) = y)
    (D : ℕ → Subgroup (Matrix (Fin r) (Fin r) ℤ_[p])ˣ)
    (stable : ∀ h, ∀ u ∈ D h, ∀ v ∈ nearbyPreimage11 N,
      (fun a => u.val *ᵥ v a) ∈ nearbyPreimage11 N)
    (iso : HasIsogenyData (fun a => matrixAction τ e (x a))
      (curriedLattice p (nearbyPreimage11 N)) t C₀) :
    let G := fun a => matrixAction τ e (x a)
    let Δ := (integralTraceGram12 G).det
    ∀ {B : Type} (A C : Matrix (Fin r) (Fin r) V),
      C * A = (Δ : V) • (1 : Matrix (Fin r) (Fin r) V) →
      ∀ (mult dims : B → ℕ) (index : (Σ j, Fin (mult j) × Fin (dims j)) ≃ Fin r),
      (∀ j, 2 ≤ mult j) →
      let Z := fun y : Fin k → V => A * linComb G y * C
      (∀ y (u j : B), u ≠ j → ∀ a h v z, Z y (index ⟨u,a,v⟩) (index ⟨j,h,z⟩) = 0) →
      (∀ y j (a h : Fin (mult j)), a ≠ h → ∀ v z, Z y (index ⟨j,a,v⟩) (index ⟨j,h,z⟩) = 0) →
      (∀ y j (a h : Fin (mult j)) v z, Z y (index ⟨j,a,v⟩) (index ⟨j,a,z⟩) =
        Z y (index ⟨j,h,v⟩) (index ⟨j,h,z⟩)) →
      t ≤ 2 * Nat.log p Δ.natAbs + Nat.log p C₀ := by
  intro G Δ B A C ca mult dims index hm₂ Z off cross sameBlock
  obtain ⟨c,hlin,upper,⟨y,lower⟩,_⟩ :=
    nearby_sand52 φ hp total localUnit β w i hi N mem D stable G iso
  let j := φ.comp (algebraMap ℤ_[p] O)
  let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 G c)
  let coeff := fun l q => ∑ a, φ (β a) * j (c a l q)
  have bound := (weighted_copy_minima35 ρ m hm P Q hPQ hQP act U VV inv
    b τ e x same p hp hu cmp).2
  refine bound (Nat.log p C₀) t A C ca F (fun l a => j (y (l,a)))
    (fun a => φ (w a)) i ?_ ?_ ?_ mult dims index hm₂ (fun l => Z (coeff l))
    ?_ (fun l => off (coeff l)) (fun l => cross (coeff l)) (fun l => sameBlock (coeff l))
  · rw [hi, map_one]
    exact isUnit_one
  · funext a
    simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      using lower a
  · intro l a
    obtain ⟨v,hv⟩ := upper l
    refine ⟨v a, fun q => ?_⟩
    rw [mul_comm (v a)]
    exact hv q a
  · intro l
    change Z (coeff l) = A * columnBlock j (fun a => φ (β a)) (nearbyBlocks12 G c) l * C
    rw [hlin l] <;> rfl

#print axioms nearby_bound66
end Q473Plus.Effect.RankTables