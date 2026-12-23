import s03_574_transvection
import s03_574_conditional

namespace Q473.Residual574
open Matrix Transvection574
open scoped commutatorElement
noncomputable section

variable {n ℓ : ℕ} [Fact ℓ.Prime]

def run (A : (Mat n ℓ)ˣ) (v : X574.V n ℓ) : X574.V n ℓ :=
  (reduce ℓ A.val *ᵥ v.1, reduce ℓ ((A⁻¹).val)ᵀ *ᵥ v.2)

theorem run_one (v : X574.V n ℓ) : run (1 : (Mat n ℓ)ˣ) v = v := by
  simp [run]

theorem run_mul (A B : (Mat n ℓ)ˣ) (v : X574.V n ℓ) :
    run (A * B) v = run A (run B v) := by
  simp only [run, _root_.mul_inv_rev, Units.val_mul, transpose_mul, map_mul, mulVec_mulVec]

def perm (A : (Mat n ℓ)ˣ) : Equiv.Perm (X574.V n ℓ) where
  toFun := run A
  invFun := run A⁻¹
  left_inv v := by rw [← run_mul, inv_mul_cancel, run_one]
  right_inv v := by rw [← run_mul, mul_inv_cancel, run_one]

def act (n ℓ : ℕ) [Fact ℓ.Prime] : (Mat n ℓ)ˣ →* Equiv.Perm (X574.V n ℓ) where
  toFun := perm
  map_one' := Equiv.ext fun v => run_one v
  map_mul' A B := Equiv.ext fun v => run_mul A B v

theorem has_top : X574.Has (act n ℓ) ⊤ := by
  intro i j hij
  refine ⟨transvection ℓ i j hij, Subgroup.mem_top _, fun v => ?_⟩
  apply Prod.ext
  · exact funext fun t => (Transvection574.shear ℓ i j hij v.1 v.2 t).1
  · exact funext fun t => (Transvection574.shear ℓ i j hij v.1 v.2 t).2

def layer (n ℓ : ℕ) [Fact ℓ.Prime] : ℕ → Subgroup (Mat n ℓ)ˣ
  | 0 => ⊤
  | h + 1 => ⁅layer n ℓ h, layer n ℓ h⁆.topologicalClosure

theorem no_fixed (hn : 2 < n) (h : ℕ) (v : X574.V n ℓ)
    (hv : ∀ A ∈ layer n ℓ h, act n ℓ A v = v) : v = 0 := by
  have base : X574.Has (act n ℓ) (layer n ℓ 0) := by
    rw [layer]
    exact has_top
  have step : ∀ d, ⁅layer n ℓ d, layer n ℓ d⁆ ≤ layer n ℓ (d + 1) := by
    intro d
    rw [layer]
    exact Subgroup.le_topologicalClosure _
  exact X574.fixed hn (X574.layers (act n ℓ) hn (layer n ℓ) base step h) v hv

end
end Q473.Residual574
