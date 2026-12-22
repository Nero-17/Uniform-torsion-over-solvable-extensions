import Mathlib

namespace Q473Plus.Effect.Atlas.Query
variable {R : Type*} [CommRing R] {t : ℕ}

theorem std_local_denominator (g : Fin t → R) (I p : Ideal R) [p.IsPrime] :
    (∀ i, ∃ s : R, s ∉ p ∧ s * g i ∈ I) ↔
    ∃ s : R, s ∉ p ∧ ∀ i, s * g i ∈ I := by
  constructor
  · intro h
    choose s hs hg using h
    have hn : (∏ i, s i) ∈ p.primeCompl :=
      Submonoid.prod_mem _ fun i _ => hs i
    refine ⟨∏ i, s i, hn, ?_⟩
    intro i
    rw [← Finset.prod_erase_mul _ s (Finset.mem_univ i), mul_assoc]
    exact Ideal.mul_mem_left I _ (hg i)
  · rintro ⟨s,hs,hg⟩ i
    exact ⟨s,hs,hg i⟩

theorem std_local_denominator_span (g : Fin t → R) (I p : Ideal R) [p.IsPrime] :
    (∀ i, ∃ s : R, s ∉ p ∧ s * g i ∈ I) ↔
    ∃ s : R, s ∉ p ∧ ∀ x ∈ Ideal.span (Set.range g), s * x ∈ I := by
  rw [std_local_denominator g I p]
  constructor
  · rintro ⟨s,hs,hg⟩
    refine ⟨s,hs,?_⟩
    intro x hx
    change x ∈ Submodule.span R (Set.range g) at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact hg i
    | zero => simp
    | add x y _ _ h k =>
      rw [mul_add]
      exact I.add_mem h k
    | smul a x _ h =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left I a h
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun i => h _ (Ideal.subset_span (Set.mem_range_self i))⟩

end Q473Plus.Effect.Atlas.Query

