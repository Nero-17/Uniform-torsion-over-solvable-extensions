import Q473Plus.Lie.TraceRank

namespace Q473Plus.Lie.Primes
open Matrix
variable {N : Type} [Fintype N] [DecidableEq N]

private theorem trace_dual_reconstruct_ce74 {I : Type} [Fintype I] [DecidableEq I]
    (E : Subalgebra ℂ (Matrix N N ℂ)) (e u : I → Matrix N N ℂ)
    (he : ∀ t, e t ∈ E) (hu : ∀ t, u t ∈ E)
    (spanE : ∀ a ∈ E, ∃ c : I → ℂ, a = ∑ t, c t • e t)
    (pair : ∀ s t, (e s * u t).trace = if s = t then 1 else 0)
    (rev : ∀ s, ∃ t : I, ∃ z : ℂ, e s = z • u t) :
    TraceBases E e u := by
  have back (s : I) (i j : N) : ∑ t, (e s * e t).trace * u t i j = e s i j := by
    obtain ⟨k,z,h⟩ := rev s
    rw [h]
    simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    simp_rw [show ∀ t, (u k * e t).trace = if t = k then 1 else 0 from
      fun t => (Matrix.trace_mul_comm _ _).trans (pair t k)]
    simp [Matrix.smul_apply]
  refine ⟨he, hu, ?_, ?_⟩
  · intro a ha i j
    obtain ⟨c,rfl⟩ := spanE a ha
    simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, pair, Matrix.sum_apply, Matrix.smul_apply]
    simp
  · intro a ha i j
    obtain ⟨c,rfl⟩ := spanE a ha
    simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, back s]

theorem trace_unit_bases_ce74 {n : ℕ} {d : Fin n → ℕ}
    (E : Subalgebra ℂ (Matrix N N ℂ))
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (mul : ∀ i a b c k, e i a b * e i c k = if b = c then e i a k else 0)
    (orth : ∀ i j, i ≠ j → ∀ a b c k, e i a b * e j c k = 0)
    (diag : ∀ i a, (e i a a).trace = (m i : ℂ))
    (mem : ∀ i a b, e i a b ∈ E)
    (sp : ∀ x ∈ E, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • e t.1 t.2.1 t.2.2) :
    TraceBases E
      (fun t : Σ i, Fin (d i) × Fin (d i) => e t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • e t.1 t.2.2 t.2.1) := by
  have hn (i : Fin n) : (m i : ℂ) ≠ 0 := by exact_mod_cast (hm i).ne'
  refine trace_dual_reconstruct_ce74 E _ _ (fun t => mem _ _ _)
    (fun t => E.smul_mem (mem _ _ _) _) sp ?_ ?_
  · rintro ⟨i,a,b⟩ ⟨j,c,k⟩
    rw [Matrix.mul_smul, Matrix.trace_smul]
    by_cases hij : i = j
    · subst j
      rw [mul]
      by_cases hbk : b = k
      · subst k
        by_cases hac : a = c
        · subst c
          simp [diag, hn]
        · have hz : (e i a c).trace = 0 := by
            calc
              _ = (e i a a * e i a c).trace := by simp [mul]
              _ = (e i a c * e i a a).trace := Matrix.trace_mul_comm _ _
              _ = 0 := by simp [mul, Ne.symm hac]
          simp [hac, hz]
      · simp [hbk]
    · have hne : (⟨i,a,b⟩ : Σ r, Fin (d r) × Fin (d r)) ≠ ⟨j,c,k⟩ :=
        fun h => hij (congrArg Sigma.fst h)
      rw [orth i j hij, if_neg hne]
      simp
  · rintro ⟨i,a,b⟩
    refine ⟨⟨i,b,a⟩, (m i : ℂ), ?_⟩
    simp [smul_smul, hn]

end Q473Plus.Lie.Primes
