import Mathlib

namespace Q473Plus.Effect.Degree

theorem line_common_denominator {K : Type} [Field K] (A : Subring K)
    [IsFractionRing A K] (M : Submodule A K) (h : M.FG) :
    ∃ d : A, d ≠ 0 ∧ ∀ x : M, (d : K) * x.val ∈ A := by
  classical
  have clear (y : K) : ∃ d : A, d ≠ 0 ∧ (d : K) * y ∈ A := by
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors A) y
    refine ⟨b.val,mem_nonZeroDivisors_iff_ne_zero.mp b.property,?_⟩
    change y * (b.val : K) = (a : K) at e
    rw [mul_comm,e]
    exact a.property
  choose d hd hd' using clear
  obtain ⟨s,hs⟩ := h
  refine ⟨∏ y ∈ s, d y, Finset.prod_ne_zero_iff.mpr (fun y _ => hd y),?_⟩
  rintro ⟨x,hx⟩
  change ((∏ y ∈ s, d y : A) : K) * x ∈ A
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem d (show y ∈ s from hy)
    rw [ha]
    change ((d y : K) * (a : K)) * y ∈ A
    rw [mul_comm (d y : K),mul_assoc]
    exact A.mul_mem a.property (hd' y)
  | zero => rw [mul_zero]; exact A.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact A.add_mem hy hz
  | smul a y _ hy =>
    rw [mul_smul_comm]
    exact A.mul_mem a.property hy

end Q473Plus.Effect.Degree

