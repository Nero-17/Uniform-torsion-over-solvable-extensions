import Q473StrataInitialGrowthNative54
import Q473StrataSupportedRankNative54
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem filterGrowthNative54 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : Type*) [Field K] (m : ι → σ →₀ ℕ) (r c : ℕ)
    (rank : ℕ → ℕ)
    (upper : ∀ d, rank d ≤ Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e})
    (lower : ∀ d, Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} ≤ rank (c*d)) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) ≤ (r : WithBot ℕ∞) ↔
    ∃ C : ℕ, ∀ d : ℕ, rank d ≤ C * (d+1)^r := by
  rw [initialGrowthNative54 K m r]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun d => (upper d).trans (h d)⟩
  · rintro ⟨C,h⟩
    refine ⟨C * (c+1)^r,?_⟩
    intro d
    have le : c*d+1 ≤ (c+1)*(d+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    exact ((lower d).trans (h _)).trans
      ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left le r)).trans_eq (by rw [mul_pow,mul_assoc]))

theorem quotientGrowthNative54 {σ ι K : Type*} [Fintype σ] [Fintype ι] [Field K]
    (m : ι → σ →₀ ℕ) (I : Ideal (MvPolynomial σ K))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (P S : ℕ → Submodule K (MvPolynomial σ K)) (hle : ∀ d, S d ≤ P d)
    (A : ℕ → Set (σ →₀ ℕ)) [∀ d, Finite ↥(A d)]
    (supp : ∀ d, ∀ p ∈ S d, ∀ n, p.coeff n ≠ 0 → n ∈ A d)
    (mono : ∀ d, ∀ a : ↥(A d), ∀ c : K, MvPolynomial.monomial a.val c ∈ S d)
    (std : ∀ d, ∀ n ∈ A d, ∀ i, ¬ m i ≤ n)
    (rep : ∀ d, ∀ p ∈ P d, ∃ s ∈ S d, Ideal.Quotient.mk I s = Ideal.Quotient.mk I p)
    (r c : ℕ) (small : ∀ d, ∀ e ∈ A d, ∀ x, e x ≤ d)
    (large : ∀ d, ∀ e : σ →₀ ℕ, (∀ x, e x ≤ d) → (∀ i, ¬ m i ≤ e) → e ∈ A (c*d)) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) ≤ (r : WithBot ℕ∞) ↔
    ∃ C : ℕ, ∀ d : ℕ, Module.finrank K ↥((P d).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      C * (d+1)^r := by
  have eq (d : ℕ) := quotientSupportedNative54 m I ctrl (P d) (S d) (hle d)
    (A d) (supp d) (mono d) (std d) (rep d)
  simp only [eq]
  apply filterGrowthNative54 K m r c (fun d => Nat.card ↥(A d))
  · intro d
    obtain ⟨g⟩ := standardCodeNative44 m d
    classical
    letI := Finite.of_injective g g.injective
    exact Nat.card_le_card_of_injective
      (fun e : ↥(A d) => (⟨e.val,small d e.val e.property,std d e.val e.property⟩ :
        {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e}))
      (fun _ _ h => by
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
  · intro d
    exact Nat.card_le_card_of_injective
      (fun e : {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} =>
        (⟨e.val,large d e.val e.property.1 e.property.2⟩ : ↥(A (c*d))))
      (fun _ _ h => by
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)

#print axioms quotientGrowthNative54
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

