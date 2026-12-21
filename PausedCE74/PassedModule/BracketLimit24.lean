import Mathlib
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]

theorem bracket_limit24
    {a b : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ}
    {A B : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]}
    {X Y : Matrix (Fin d) (Fin d) ℤ_[p]}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hA : Tendsto A atTop (𝓝 X)) (hB : Tendsto B atTop (𝓝 Y)) :
    Tendsto (fun m => ⁅a m, b m⁆) atTop (𝓝 1) ∧
    Tendsto (fun m => (A m * B m - B m * A m) * ((a m)⁻¹).val * ((b m)⁻¹).val)
      atTop (𝓝 (X * Y - Y * X)) := by
  constructor
  · simpa only [commutatorElement_def, inv_one, mul_one] using
      (((ha.mul hb).mul ha.inv).mul hb.inv)
  · have ia := (Units.continuous_val.tendsto _).comp ha.inv
    have ib := (Units.continuous_val.tendsto _).comp hb.inv
    simpa only [Function.comp_apply, inv_one, Units.val_one, mul_one] using
      ((((hA.mul hB).sub (hB.mul hA)).mul ia).mul ib)

theorem matrix_span_ann24
    (S : Set (Matrix (Fin d) (Fin d) ℤ_[p])) (x : Fin d → ℤ_[p])
    (kill : ∀ A ∈ S, A *ᵥ x = 0) :
    ∀ A ∈ Submodule.span ℤ_[p] S, A *ᵥ x = 0 := by
  intro A hA
  induction hA using Submodule.span_induction with
  | mem B hB => exact kill B hB
  | zero => exact Matrix.zero_mulVec x
  | add B C _ _ hB hC => rw [Matrix.add_mulVec, hB, hC, add_zero]
  | smul r B _ hB => rw [Matrix.smul_mulVec, hB, smul_zero]

end Q473Plus.Lie.Grid.Model
