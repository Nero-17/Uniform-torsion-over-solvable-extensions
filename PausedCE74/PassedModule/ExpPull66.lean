import ExpRemainderSum65
import DerivedInitial24

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Filter Topology
variable {p d : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_pull66
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (inj : Function.Injective ι) (m : ℕ) (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (u : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hs : HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ (m+2) • X)) ^ i) (exp (ι ((p : ℤ_[p]) ^ (m+2) • X))))
    (hu : exp (ι ((p : ℤ_[p]) ^ (m+2) • X)) = ι u.val) :
    ∃ Z, u.val - 1 = (p : ℤ_[p]) ^ (m+2) • (X + (p : ℤ_[p]) ^ m • Z) := by
  obtain ⟨Z, hZ⟩ := exp_matrix_remainder_sum65 ι cont m X hs
  rw [hu] at hZ
  refine ⟨Z, inj ?_⟩
  rw [map_sub, map_one, smul_add, smul_smul, ← pow_add, map_add, ← hZ]
  abel

theorem exp_initial_limits66
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (inj : Function.Injective ι) (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hs : ∀ m : ℕ, HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ (m+2) • X)) ^ i) (exp (ι ((p : ℤ_[p]) ^ (m+2) • X))))
    (hu : ∀ m : ℕ, exp (ι ((p : ℤ_[p]) ^ (m+2) • X)) = ι (u m).val) :
    ∃ Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p],
      (∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ (m+2) • (X + (p : ℤ_[p]) ^ m • Z m)) ∧
      Tendsto (fun m => X + (p : ℤ_[p]) ^ m • Z m) atTop (𝓝 X) ∧
      Tendsto (fun m => (u m).val) atTop (𝓝 1) ∧
      Tendsto (fun m => ((u m)⁻¹).val) atTop (𝓝 1) := by
  choose Z hZ using fun m => exp_pull66 ι cont inj m X (u m) (hs m) (hu m)
  have hr : Tendsto (fun m : ℕ => m+2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hm.trans (Nat.le_add_right m 2)
  obtain ⟨hX, hv⟩ := derived_initial_limits24 X Z _ hr u hZ
  exact ⟨Z, hZ, hX, hv, derived_initial_inverse24
    (fun m => X + (p : ℤ_[p]) ^ m • Z m) _ hr u hZ⟩

end Q473Plus.Lie.Grid.Model
