import Q473StrataStandardQuotientDimNative68
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem wordMonomialNative68 {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (w : List σ) : ∃ m : σ →₀ ℕ, m.sum (fun _ n => n) = w.length ∧
      (w.map (fun i => Ideal.Quotient.mk I (X i))).prod =
        Ideal.Quotient.mk I (monomial m 1) := by
  classical
  induction w with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons i w ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨Finsupp.single i 1 + m,?_,?_⟩
    · rw [Finsupp.sum_add_index (by simp) (by intros; rfl),hm]
      simp [add_comm]
    · rw [List.map_cons,List.prod_cons,he,← map_mul]
      change Ideal.Quotient.mk I (monomial (Finsupp.single i 1) 1 * monomial m 1) = _
      rw [monomial_mul,one_mul]

theorem reductionSpanNative68 {σ K ι : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (m : ι → σ →₀ ℕ) (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (wf : WellFounded lt)
    (step : ∀ e, (∃ i, m i ≤ e) → Ideal.Quotient.mk I (monomial e 1) ∈
      Submodule.span K {a | ∃ t, lt t e ∧ t.sum (fun _ n => n) ≤ e.sum (fun _ n => n) ∧
        Ideal.Quotient.mk I (monomial t 1) = a})
    (d : ℕ) (e : σ →₀ ℕ) (he : e.sum (fun _ n => n) ≤ d) :
    ∃ p : MvPolynomial σ K, Ideal.Quotient.mk I p = Ideal.Quotient.mk I (monomial e 1) ∧
      ∀ t, p.coeff t ≠ 0 → (∀ x, t x ≤ d) ∧ ∀ i, ¬ m i ≤ t := by
  classical
  induction e using wf.induction with
  | h e ih =>
    by_cases h : ∃ i, m i ≤ e
    · have hs := step e h
      generalize Ideal.Quotient.mk I (monomial e 1) = a at hs ⊢
      induction hs using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨t,ht,hle,rfl⟩ := ha
        exact ih t ht (hle.trans he)
      | zero => exact ⟨0,by simp,by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨p,hp,sp⟩ := ha
        obtain ⟨q,hq,sq⟩ := hb
        refine ⟨p+q,by rw [map_add,hp,hq],?_⟩
        intro t ht
        by_cases htp : p.coeff t = 0
        · exact sq t (by simpa [htp] using ht)
        · exact sp t htp
      | smul r a _ ha =>
        obtain ⟨p,hp,sp⟩ := ha
        refine ⟨r • p,?_,?_⟩
        · change (Ideal.Quotient.mkₐ K I) (r • p) = _
          rw [map_smul]
          exact congrArg (fun b => r • b) hp
        · intro t ht
          exact sp t (fun hz => ht (by simp [hz]))
    · refine ⟨monomial e 1,rfl,?_⟩
      intro t ht
      have eq : e = t := by
        by_contra ne
        exact ht (by simp [coeff_monomial,ne,Ne.symm ne])
      subst t
      refine ⟨?_,fun i hi => h ⟨i,hi⟩⟩
      intro x
      by_cases hx : x ∈ e.support
      · exact (Finset.single_le_sum (f := fun y => e y) (fun _ _ => Nat.zero_le _) hx).trans he
      · simpa [Finsupp.notMem_support_iff.mp hx] using Nat.zero_le d

#print axioms reductionSpanNative68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
