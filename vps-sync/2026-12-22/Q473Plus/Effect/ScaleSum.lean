import Q473Plus.Effect.SectionGate
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

theorem scaleSumIff (H : Fin l → S) (e b c : ℕ) (s : S) (W : J → S)
    (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K) (u : Sˣ) :
    (∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ a, (H (w k a) * (u : S))) =
      s / (u : S) * (H i * (u : S) * (W j * (u : S)^b * (H q * (u : S))^c)^e)) ↔
    ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ a, H (w k a)) =
      s * (H i * (W j * H q ^ c)^e) := by
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun q => ?_
  have rhs : s / (u : S) * (H i * (u : S) * (W j * (u : S)^b * (H q * (u : S))^c)^e) =
      s * (H i * (W j * H q ^ c)^e) * (((u : S)^(b+c))^e) := by
    rw [show W j * (u : S)^b * (H q * (u : S))^c = (W j * H q ^ c) * (u : S)^(b+c) by
          rw [mul_pow,pow_add]
          ring, mul_pow]
    have hu : (u : S) ≠ 0 := u.ne_zero
    field_simp
  rw [rhs]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← smul_mul_assoc, ← Finset.sum_mul]
  exact ⟨fun h => mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ u.ne_zero)) h,
    fun h => congrArg (· * (((u : S)^(b+c))^e)) h⟩

end Q473Plus.Effect

