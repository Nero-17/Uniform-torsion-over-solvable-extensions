import Mathlib

namespace Q473.ErrorGroup
open scoped commutatorElement

variable {R : Type*} [Ring R]

structure Filtration (R : Type*) [Ring R] where
  Q : ℕ → AddSubgroup R
  dec : Antitone Q
  prod : ∀ {i j : ℕ} {x y : R}, x ∈ Q i → y ∈ Q j → x * y ∈ Q (i+j)

namespace Filtration

variable (F : Filtration R)

theorem right_mul {i j : ℕ} {x y : R} (hx : x ∈ F.Q i) (hy : y - 1 ∈ F.Q j) :
    x * y ∈ F.Q i := by
  have h : x * (y - 1) ∈ F.Q i := F.dec (Nat.le_add_right i j) (F.prod hx hy)
  simpa only [mul_sub, mul_one, sub_add_cancel] using (F.Q i).add_mem h hx

theorem mul_close {i : ℕ} {x y : R} (hx : x - 1 ∈ F.Q i) (hy : y - 1 ∈ F.Q i) :
    x * y - 1 ∈ F.Q i := by
  simpa only [sub_mul, one_mul, sub_add_sub_cancel] using
    (F.Q i).add_mem (F.right_mul hx hy) hy

def D (i : ℕ) : Subgroup Rˣ where
  carrier := {u | (u : R) - 1 ∈ F.Q i ∧ (↑(u⁻¹) : R) - 1 ∈ F.Q i}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    exact ⟨F.mul_close hu.1 hv.1, by
      rw [mul_inv_rev, Units.val_mul]
      exact F.mul_close hv.2 hu.2⟩
  inv_mem' := by
    intro u hu
    exact ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem anti : Antitone F.D := by
  intro i j hij u hu
  exact ⟨F.dec hij hu.1, F.dec hij hu.2⟩

theorem forward {i j : ℕ} {u v : Rˣ} (hu : u ∈ F.D i) (hv : v ∈ F.D j) :
    (↑(⁅u,v⁆) : R) - 1 ∈ F.Q (i+j) := by
  have rev := F.prod hv.1 hu.1
  rw [Nat.add_comm j i] at rev
  have diff : (u : R) * v - (v : R) * u ∈ F.Q (i+j) := by
    have h := (F.Q (i+j)).sub_mem (F.prod hu.1 hv.1) rev
    convert h using 1
    noncomm_ring
  have h := F.right_mul (F.right_mul diff hu.2) hv.2
  rw [sub_mul, sub_mul, mul_assoc (v : R) (u : R), Units.mul_inv, mul_one,
    Units.mul_inv] at h
  rw [commutatorElement_def]
  simpa only [Units.val_mul] using h

theorem comm (i j : ℕ) : ⁅F.D i, F.D j⁆ ≤ F.D (i+j) := by
  apply Subgroup.commutator_le.mpr
  intro u hu v hv
  refine ⟨F.forward hu hv, ?_⟩
  have h := F.forward hv hu
  rw [Nat.add_comm j i] at h
  have eq : ⁅u,v⁆⁻¹ = ⁅v,u⁆ := by
    simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
  rw [eq]
  exact h

theorem error (t n : ℕ) :
    ⁅F.D (t+8*n), F.D t⁆ ≤ F.D (2*t+8*n) ∧
    ⁅F.D t, F.D (t+8*n)⁆ ≤ F.D (2*t+8*n) ∧
    ⁅F.D (t+8*n), F.D (t+8*n)⁆ ≤ F.D (2*t+8*n) := by
  refine ⟨(F.comm _ _).trans (F.anti ?_), (F.comm _ _).trans (F.anti ?_),
    (F.comm _ _).trans (F.anti ?_)⟩ <;> omega

end Filtration
end Q473.ErrorGroup
