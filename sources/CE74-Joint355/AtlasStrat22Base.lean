import Q473Plus.Effect.PrincipalDrop

namespace Q473Plus.Effect.AtlasStrat22

def baseRank (S : Type) [CommRing S] (m : ℕ) : Prop :=
  (Subsingleton S ∧ m = 0) ∨
  ∃ e : ℕ, ringKrullDim S = e ∧ m = e + 1

theorem principal_base_rank (K A : Type) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (s : A) (hs : s ≠ 0) :
    ∃ d m : ℕ, ringKrullDim A = d ∧ baseRank A (d+1) ∧
      baseRank (A ⧸ Ideal.span {s}) m ∧ m < d+1 ∧
      ∀ t, baseRank (A ⧸ Ideal.span {s}) t → t < d+1 := by
  obtain ⟨d,_,hd,_⟩ := normalize_coordinates K A
  have bound := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hs)
  rw [hd] at bound
  have drop : ∀ t, baseRank (A ⧸ Ideal.span {s}) t → t < d+1 := by
    intro t ht
    rcases ht with ⟨_,rfl⟩ | ⟨e,he,rfl⟩
    · exact Nat.zero_lt_succ _
    · rw [he] at bound
      apply Nat.lt_succ_of_le
      exact_mod_cast bound
  have existsRank : ∃ m, baseRank (A ⧸ Ideal.span {s}) m := by
    cases subsingleton_or_nontrivial (A ⧸ Ideal.span {s}) with
    | inl h => exact ⟨0, Or.inl ⟨h,rfl⟩⟩
    | inr h =>
      obtain ⟨e,_,he,_⟩ := normalize_coordinates K (A ⧸ Ideal.span {s})
      exact ⟨e+1, Or.inr ⟨e,he,rfl⟩⟩
  obtain ⟨m,hm⟩ := existsRank
  exact ⟨d,m,hd,Or.inr ⟨d,hd,rfl⟩,hm,drop m hm,drop⟩

#print axioms principal_base_rank
end Q473Plus.Effect.AtlasStrat22
