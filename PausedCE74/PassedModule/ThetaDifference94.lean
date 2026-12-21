import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic

namespace Cartier473

theorem thetaDifference94 {L : Type*} [AddCommGroup L]
    (P : AddSubgroup L) (inversion : L →+ L)
    (picardInverse : ∀ x ∈ P, inversion x = -x)
    (a b : L) (symmetricA : inversion a = a) (symmetricB : inversion b = b)
    (samePolarization : a - b ∈ P) :
    inversion (a - b) = a - b ∧
    (2 : ℕ) • (a - b) = 0 ∧
    ∀ N : ℕ, (2 * N) • a = (2 * N) • b := by
  have fixed : inversion (a - b) = a - b := by
    rw [map_sub, symmetricA, symmetricB]
  have neg : a - b = -(a - b) := fixed.symm.trans (picardInverse _ samePolarization)
  have torsion : (2 : ℕ) • (a - b) = 0 := by
    rw [two_nsmul]
    exact (congrArg (fun x : L => x + (a - b)) neg).trans (neg_add_cancel _)
  refine ⟨fixed, torsion, ?_⟩
  intro N
  apply sub_eq_zero.mp
  rw [← smul_sub, Nat.mul_comm 2 N, mul_smul, torsion, smul_zero]

end Cartier473
