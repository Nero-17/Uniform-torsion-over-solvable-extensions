import Q473StrataActualStepNative70
import Q473StrataReductionDimNative68
import Q473StrataLeadingSupportNative35
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem actualBasisDimNative70 {σ K ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ K)) (g : ι → MvPolynomial σ K) (m : ι → σ →₀ ℕ)
    (mem : ∀ i, g i ∈ I)
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (wf : WellFounded lt)
    (add : ∀ a b c, lt a b → lt (c+a) (c+b))
    (deg : ∀ a b, lt a b → a.sum (fun _ n => n) ≤ b.sum (fun _ n => n))
    (lead : ∀ i, (g i).coeff (m i) ≠ 0)
    (tail : ∀ i t, (g i).coeff t ≠ 0 → t ≠ m i → lt t (m i)) :
    ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  apply reductionDimNative68 I m ctrl lt wf
  rintro e ⟨i,hi⟩
  have h := actualStepNative70 I (g i) (mem i) (m i) e hi (lead i)
    {t | lt t e} (by
      intro t ht ne
      have hlt := add t (m i) (e-m i) (tail i t ht ne)
      rw [tsub_add_cancel_of_le hi] at hlt
      exact hlt)
  refine Submodule.span_mono ?_ h
  rintro a ⟨t,ht,rfl⟩
  exact ⟨t,ht,deg t e ht,rfl⟩

theorem specializedBasisDimNative70 {σ K ι R : Type*} [Field K] [CommRing R]
    [Fintype σ] [Fintype ι] (f : R →+* K)
    (I : Ideal (MvPolynomial σ K)) (g : ι → MvPolynomial σ R) (m : ι → σ →₀ ℕ)
    (span : I = Ideal.span (Set.range (fun i => MvPolynomial.map f (g i))))
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (wf : WellFounded lt)
    (add : ∀ a b c, lt a b → lt (c+a) (c+b))
    (deg : ∀ a b, lt a b → a.sum (fun _ n => n) ≤ b.sum (fun _ n => n))
    (lead : R) (hl : f lead ≠ 0) (hc : ∀ i, (g i).coeff (m i) = lead)
    (tail : ∀ i t, (g i).coeff t ≠ 0 → t ≠ m i → lt t (m i)) :
    ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  have h := leadingSupportNative35 f g lead m lt hl hc tail
  refine actualBasisDimNative70 I (fun i => MvPolynomial.map f (g i)) m ?_ ctrl lt wf add deg
    (fun i => (h i).2.1) (fun i => (h i).2.2)
  intro i
  rw [span]
  exact Ideal.subset_span ⟨i,rfl⟩

#print axioms specializedBasisDimNative70
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
