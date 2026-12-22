import Mathlib
namespace Q473Plus.Dominance

theorem finite_common_denominator {A S : Type} [CommRing A] [IsDomain A]
    [CommRing S] [Algebra A S] [Module.Finite A S] (B : Subalgebra A S)
    (h : ∀ x : S, ∃ a : A, a ≠ 0 ∧ a • x ∈ B) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : S, a • x ∈ B := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := A) (M := S)
  choose a ha hb using h
  refine ⟨∏ x ∈ s, a x, Finset.prod_ne_zero_iff.mpr (fun x _ => ha x), ?_⟩
  intro x
  have hx : x ∈ Submodule.span A (↑s : Set S) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rw [← Finset.prod_erase_mul _ _ hy, mul_smul]
    exact B.smul_mem (hb y) _
  | zero => rw [smul_zero]; exact B.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact B.add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact B.smul_mem hx c

#print axioms finite_common_denominator
end Q473Plus.Dominance
