import Mathlib

namespace Q473Plus.Effect.Degree

variable {K ι : Type} [Field K] (v : ι → K) (A B : Subring K)

theorem line_span (hAB : A ≤ B) :
    Submodule.span B (Set.range v) =
      Submodule.span B (↑(Submodule.span A (Set.range v)) : Set K) := by
  apply le_antisymm
  · exact Submodule.span_mono (fun _ hx => Submodule.subset_span hx)
  · apply Submodule.span_le.mpr
    intro x hx
    change x ∈ Submodule.span A (Set.range v) at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      exact (Submodule.span B (Set.range v)).smul_mem (⟨a.val,hAB a.property⟩ : B) hy

theorem line_denominator (M : Submonoid A)
    (hb : ∀ b : B, ∃ s : M, ((s.val : A) : K) * (b : K) ∈ A)
    (x : K) (hx : x ∈ Submodule.span B (Set.range v)) :
    ∃ s : M, ((s.val : A) : K) * x ∈ Submodule.span A (Set.range v) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine ⟨1, ?_⟩
    change (1 : K) * y ∈ Submodule.span A (Set.range v)
    rw [one_mul]
    exact Submodule.subset_span hy
  | zero => exact ⟨1, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨s,hs⟩ := hy
    obtain ⟨t,ht⟩ := hz
    refine ⟨s * t, ?_⟩
    change (s.val : K) * (t.val : K) * (y + z) ∈ Submodule.span A (Set.range v)
    rw [mul_add, mul_assoc, mul_left_comm (s.val : K) (t.val : K) y, mul_assoc]
    exact Submodule.add_mem _ ((Submodule.span A (Set.range v)).smul_mem t.val hs)
      ((Submodule.span A (Set.range v)).smul_mem s.val ht)
  | smul b y _ hy =>
    obtain ⟨s,hs⟩ := hb b
    obtain ⟨t,ht⟩ := hy
    refine ⟨s * t, ?_⟩
    change (s.val : K) * (t.val : K) * ((b : K) * y) ∈ Submodule.span A (Set.range v)
    rw [mul_mul_mul_comm]
    exact (Submodule.span A (Set.range v)).smul_mem (⟨_,hs⟩ : A) ht

end Q473Plus.Effect.Degree

