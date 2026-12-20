import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Nakayama

namespace Q473Plus.Lie.Grid
open IsLocalRing
variable {A : Type} [CommRing A] [IsLocalRing A]

theorem maximalIdeal_le_of_cotangent (J : Ideal A) (fg : (maximalIdeal A).FG)
    (h : ∀ z : (maximalIdeal A).Cotangent,
      ∃ y : maximalIdeal A, (y : A) ∈ J ∧ (maximalIdeal A).toCotangent y = z) :
    maximalIdeal A ≤ J := by
  apply Submodule.le_of_le_smul_of_le_jacobson fg
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  intro x hx
  obtain ⟨y, hy, he⟩ := h ((maximalIdeal A).toCotangent ⟨x,hx⟩)
  have hd : x - (y : A) ∈ maximalIdeal A ^ 2 :=
    (Ideal.toCotangent_eq (maximalIdeal A)).mp he.symm
  rw [pow_two] at hd
  exact Submodule.mem_sup.mpr
    ⟨y, hy, x - (y : A), hd, add_sub_cancel _ _⟩

end Q473Plus.Lie.Grid
