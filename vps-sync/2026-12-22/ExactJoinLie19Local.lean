import Q473Plus.Lie.Expression

namespace Q473Plus.Lie.Greenberg

theorem common_local_denominator {A : Type} [CommRing A] [DecidableEq A]
    (I : Ideal A) (hp : I.IsPrime) (F G : Finset A)
    (localGen : ∀ a ∈ F, ∃ q : A, q ∉ I ∧ q * a ∈ Ideal.span (G : Set A)) :
    ∃ q : A, q ∉ I ∧ ∀ a ∈ F, ∃ u : Expression A, u.value G = q * a := by
  have hspan : ∃ q : A, q ∉ I ∧ ∀ a ∈ F, q * a ∈ Ideal.span (G : Set A) := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨1, fun h => hp.ne_top (eq_top_iff.mpr (fun x _ => by
        simpa using I.mul_mem_left x h)), by simp⟩
    | @insert a F ha ih =>
      obtain ⟨r, hr, hra⟩ := localGen a (Finset.mem_insert_self a F)
      obtain ⟨q, hq, hqF⟩ := ih (fun b hb =>
        localGen b (Finset.mem_insert_of_mem hb))
      refine ⟨r * q, fun h => (hp.mem_or_mem h).elim hr hq, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [mul_comm r q, mul_assoc]
        exact Ideal.mul_mem_left _ q hra
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ r (hqF b hb)
  obtain ⟨q, hq, hqF⟩ := hspan
  exact ⟨q, hq, fun a ha => Expression.express G (hqF a ha)⟩

theorem common_local_denominator_jacobian {A : Type} [CommRing A] [DecidableEq A]
    (I : Ideal A) (hp : I.IsPrime) (F G : Finset A)
    (localGen : ∀ a ∈ F, ∃ q : A, q ∉ I ∧ q * a ∈ Ideal.span (G : Set A))
    (J : A) (hJ : J ∉ I) :
    ∃ q : A, q ∉ I ∧ q * J ∉ I ∧
      ∀ a ∈ F, ∃ u : Expression A, u.value G = q * a := by
  obtain ⟨q, hq, hqF⟩ := common_local_denominator I hp F G localGen
  exact ⟨q, hq, fun h => (hp.mem_or_mem h).elim hq hJ, hqF⟩

end Q473Plus.Lie.Greenberg
