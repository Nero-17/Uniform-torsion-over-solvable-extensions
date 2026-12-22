import Mathlib
namespace Q473Plus.Dominance

theorem uniform_kernel_denominator (A B T : Type) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [IsNoetherianRing B] [CommRing T] [Algebra B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) T] :
    ∃ a : A, a ≠ 0 ∧ ∀ x : B, algebraMap B T x = 0 → algebraMap A B a * x = 0 := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (RingHom.ker (algebraMap B T))
  have clear (x : B) : ∃ a : A, a ≠ 0 ∧ (x ∈ s → algebraMap A B a * x = 0) := by
    by_cases hx : x ∈ s
    · have h : algebraMap B T x = 0 := RingHom.mem_ker.mp (hs ▸ Submodule.subset_span hx)
      obtain ⟨⟨b,hb⟩,eq⟩ := (IsLocalization.map_eq_zero_iff
        (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) T x).mp h
      obtain ⟨a,ha,rfl⟩ := hb
      exact ⟨a,nonZeroDivisors.ne_zero ha,fun _ => eq⟩
    exact ⟨1,one_ne_zero,fun h => (hx h).elim⟩
  choose a ha zero using clear
  refine ⟨∏ x ∈ s, a x,Finset.prod_ne_zero_iff.mpr (fun x _ => ha x),?_⟩
  intro x hx
  have mem : x ∈ Submodule.span B (↑s : Set B) := by
    rw [hs]
    exact RingHom.mem_ker.mpr hx
  clear hx
  induction mem using Submodule.span_induction with
  | mem y hy =>
    rw [← Finset.prod_erase_mul _ _ hy,map_mul,mul_assoc,zero y hy,mul_zero]
  | zero => exact mul_zero _
  | add _ _ _ _ hi hj => rw [mul_add,hi,hj,add_zero]
  | smul c y _ hi => rw [smul_eq_mul,mul_left_comm,hi,mul_zero]

#print axioms uniform_kernel_denominator
end Q473Plus.Dominance
