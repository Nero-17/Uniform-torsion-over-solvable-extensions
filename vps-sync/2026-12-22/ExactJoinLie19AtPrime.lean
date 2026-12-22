import Q473Plus.Lie.Expression

namespace Q473Plus.Lie.Greenberg

theorem local_generation_of_map_le {A : Type} [CommRing A]
    (P : Ideal A) [P.IsPrime] (F G : Finset A)
    (h : (Ideal.span (F : Set A)).map (algebraMap A (Localization.AtPrime P)) ≤
      (Ideal.span (G : Set A)).map (algebraMap A (Localization.AtPrime P))) :
    ∀ a ∈ F, ∃ q : A, q ∉ P ∧ q * a ∈ Ideal.span (G : Set A) := by
  intro a ha
  have hm : algebraMap A (Localization.AtPrime P) a ∈
      (Ideal.span (G : Set A)).map (algebraMap A (Localization.AtPrime P)) :=
    h (Ideal.mem_map_of_mem _ (Ideal.subset_span ha))
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl (Localization.AtPrime P)] at hm
  obtain ⟨q,hq,hqa⟩ := hm
  exact ⟨q,hq,hqa⟩

theorem chart_clear_multiplier {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra ℚ B] [DecidableEq A]
    (M : Submonoid A) [IsLocalization M B]
    (G : Finset A)
    (hm : ∀ a ∈ M, ∃ n : ℕ, 0 < n ∧ a = n)
    (P : Ideal B) (hp : P.IsPrime) (a : A)
    (b : B) (hb : b ∉ P) (hba : b * algebraMap A B a ∈ rational (algebraMap A B) G) :
    ∃ q : A, algebraMap A B q ∉ P ∧ q*a ∈ Ideal.span (G : Set A) := by
  obtain ⟨c,u,hu⟩ := clear_chart M b
  have hc : algebraMap A B (c*a) ∈ rational (algebraMap A B) G := by
    rw [map_mul,hu,mul_assoc]
    exact Ideal.mul_mem_left _ _ hba
  obtain ⟨n,e,he⟩ := Expression.clear G M hm hc
  have hn : IsUnit (((n + 1 : ℕ) : B)) := by
    have hnq : IsUnit (((n + 1 : ℕ) : ℚ)) :=
      isUnit_iff_ne_zero.mpr (by positivity)
    simpa only [map_natCast] using hnq.map (algebraMap ℚ B)
  refine ⟨((n+1 : ℕ) : A)*c,?_,?_⟩
  · rw [map_mul,map_natCast,hu,← mul_assoc]
    intro h
    rcases hp.mem_or_mem h with hv | h'
    · exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hv (hn.mul u.isUnit))
    · exact hb h'
  · rw [mul_assoc,← he]
    exact Expression.mem G e

end Q473Plus.Lie.Greenberg
