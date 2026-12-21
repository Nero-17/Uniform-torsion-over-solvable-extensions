import Q473StrataStandardCodeNative44
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped Classical

theorem standardGrowthNative46 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (m : ι → σ →₀ ℕ) (r : ℕ) (hr : ∀ S : Finset σ, (∀ i, ¬ (m i).support ⊆ S) → S.card ≤ r) :
    ∃ C : ℕ, ∀ d : ℕ,
      Nat.card {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ (∀ i, ¬ m i ≤ e)} ≤ C * (d+1)^r := by
  classical
  let A := {S : Finset σ // ∀ i, ¬ (m i).support ⊆ S}
  let t := fun x : σ => Finset.univ.sup (fun i => m i x)
  let w := fun S : A => ∏ x : {x : σ // x ∉ S.val}, t x.val
  refine ⟨∑ S : A, w S,?_⟩
  intro d
  obtain ⟨f⟩ := standardCodeNative44 m d
  apply le_trans (Nat.card_le_card_of_injective f f.injective)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [mul_comm (w S)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (hr S.val S.property))

#print axioms standardGrowthNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
