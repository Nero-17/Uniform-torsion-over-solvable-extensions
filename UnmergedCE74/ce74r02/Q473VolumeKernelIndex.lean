import Q473VolumeMod3
import Q473VolumeReturn

namespace Q473Plus.Cad

variable {ι W : Type} [Fintype ι] [AddCommGroup W]
local notation "Lat" => (ι → ℤ)

def rayThreeKernel (ρ : Multiplicative W →* (Lat ≃ₗ[ℤ] Lat)) : AddSubgroup W where
  carrier := {w | ∀ x, ∃ y : Lat, ρ (Multiplicative.ofAdd w) x - x = (3 : ℤ) • y}
  zero_mem' := by
    intro x
    exact ⟨0, by simp⟩
  add_mem' := by
    intro u v hu hv x
    obtain ⟨y, hy⟩ := hu (ρ (Multiplicative.ofAdd v) x)
    obtain ⟨z, hz⟩ := hv x
    refine ⟨y + z, ?_⟩
    change ρ (Multiplicative.ofAdd u * Multiplicative.ofAdd v) x - x = _
    rw [map_mul, smul_add, ← hy, ← hz]
    change ρ (Multiplicative.ofAdd u) (ρ (Multiplicative.ofAdd v) x) - x = _
    abel
  neg_mem' := by
    intro u hu x
    let T := ρ (Multiplicative.ofAdd u)
    obtain ⟨y, hy⟩ := hu (T⁻¹ x)
    change T (T⁻¹ x) - T⁻¹ x = (3 : ℤ) • y at hy
    change ∃ y : Lat, ρ ((Multiplicative.ofAdd u)⁻¹) x - x = (3 : ℤ) • y
    rw [map_inv]
    refine ⟨-y, ?_⟩
    have hc : T (T⁻¹ x) = x := T.apply_symm_apply x
    rw [hc] at hy
    rw [smul_neg, ← hy, neg_sub]

theorem rayThreeKernel_index (ρ : Multiplicative W →* (Lat ≃ₗ[ℤ] Lat))
    (v : W) (fin : orderOf (ρ (Multiplicative.ofAdd v)) ≠ 0) :
    IsLeast {n : ℕ | 0 < n ∧ n • v ∈ rayThreeKernel ρ}
      (orderOf (ρ (Multiplicative.ofAdd v))) ∧
    ∀ x : W ⧸ rayThreeKernel ρ, ∀ n : ℕ,
      (fun y : W ⧸ rayThreeKernel ρ => y + QuotientAddGroup.mk v)^[n] x = x ↔
        orderOf (ρ (Multiplicative.ofAdd v)) ∣ n := by
  let T := ρ (Multiplicative.ofAdd v)
  have mem (n : ℕ) : n • v ∈ rayThreeKernel ρ ↔ orderOf T ∣ n := by
    change (∀ x, ∃ y : Lat, ρ (Multiplicative.ofAdd (n • v)) x - x = (3 : ℤ) • y) ↔ _
    have he : Multiplicative.ofAdd (n • v) = Multiplicative.ofAdd v ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, pow_succ, ← ih]; rfl
    rw [he, map_pow, orderOf_dvd_iff_pow_eq_one]
    change (∀ x, ∃ y : Lat, (T ^ n) x - x = (3 : ℤ) • y) ↔ T ^ n = 1
    constructor
    · intro h
      apply mod3_integral_torsion_free _ h (orderOf T) (Nat.pos_of_ne_zero fin)
      rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    · intro h x
      exact ⟨0, by rw [h]; simp⟩
  refine ⟨⟨⟨Nat.pos_of_ne_zero fin, (mem _).mpr (dvd_refl _)⟩, ?_⟩, ?_⟩
  · intro n hn
    exact Nat.le_of_dvd hn.1 ((mem n).mp hn.2)
  · intro x n
    exact (Q473.Volume.winding_return_iff _ v x n).trans (mem n)

end Q473Plus.Cad

