import Q473StrataWordLowerNative64
import Q473StrataWordRankNative62
import Q473StrataIntegralDimNative64
import Q473StrataNormalizedDimensionNative62
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
open scoped ENat

theorem quotientWordGrowthNative64 {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) [Nontrivial (MvPolynomial σ K ⧸ I)] :
    ∃ s a b t : ℕ, ringKrullDim (MvPolynomial σ K ⧸ I) = (s : WithBot ℕ∞) ∧
      (∀ d : ℕ, (d+1)^s ≤ Module.finrank K
        ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) (a*d))) ∧
      (∀ d : ℕ, Module.finrank K
        ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d) ≤ t*(b*d+1)^s) := by
  classical
  obtain ⟨s,g,hi,hf,hd⟩ := quotientDimNative64 I
  let x : σ → MvPolynomial σ K ⧸ I := fun i => Ideal.Quotient.mk I (X i)
  choose degree hdeg using fun i : Fin s => quotientWordsNative64 I (g (X i))
  let D := Finset.univ.sup degree
  have hD (i : Fin s) : g (X i) ∈ wordSpaceNative64 K x D :=
    wordMonoNative64 x (Finset.le_sup (f := degree) (Finset.mem_univ i)) (hdeg i)
  obtain ⟨t,b,hu⟩ := wordRankNative62 g hf x
  exact ⟨s,D*s,b,t,hd,wordLowerNative64 x g hi D hD,hu⟩

theorem quotientInitialNative64 {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ K)) [Nontrivial (MvPolynomial σ K ⧸ I)]
    (m : ι → σ →₀ ℕ) (hm : ∀ i, m i ≠ 0) (c : ℕ)
    (upper : ∀ d, Module.finrank K ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d)
      ≤ Nat.card {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e})
    (lower : ∀ d, Nat.card {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} ≤
      Module.finrank K ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) (c*d))) :
    ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  obtain ⟨s,a,b,t,hd,lo,hi⟩ := quotientWordGrowthNative64 I
  exact hd.trans (normalizedInitialDimNative62 K m hm
    (fun d => Module.finrank K ↥(wordSpaceNative64 K (fun i => Ideal.Quotient.mk I (X i)) d))
    s a b t c lo hi upper lower).symm

#print axioms quotientInitialNative64
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
