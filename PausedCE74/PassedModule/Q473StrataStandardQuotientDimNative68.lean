import Q473StrataStandardWordLowerNative68
import Q473StrataStandardWordUpperNative68
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem standardQuotientDimNative68 {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ K)) (m : ι → σ →₀ ℕ)
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (rep : ∀ w : List σ, ∃ p : MvPolynomial σ K,
      Ideal.Quotient.mk I p = (w.map (fun i => Ideal.Quotient.mk I (X i))).prod ∧
      ∀ e, p.coeff e ≠ 0 → (∀ x, e x ≤ w.length) ∧ ∀ i, ¬ m i ≤ e) :
    ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  classical
  by_cases hI : I = ⊤
  · obtain ⟨n,hn,i,hmi⟩ := ctrl 1 (by rw [hI]; trivial) one_ne_zero
    have hn0 : n = 0 := by
      by_contra h
      exact hn (by simp [coeff_one,h,Ne.symm h])
    have hm : m i = 0 := by
      rw [hn0] at hmi
      exact le_antisymm hmi (fun _ => Nat.zero_le _)
    have hJ : initialSpanNative38 K m = ⊤ := by
      have hone : (1 : MvPolynomial σ K) ∈ initialSpanNative38 K m := by
        apply Ideal.subset_span
        exact ⟨i,by simp [hm]⟩
      apply top_unique
      intro r _
      simpa using (initialSpanNative38 K m).mul_mem_left r hone
    rw [hJ,hI]
  · letI : Nontrivial (MvPolynomial σ K ⧸ I) := by
      refine ⟨⟨1,0,?_⟩⟩
      intro he
      apply hI
      have hone : (1 : MvPolynomial σ K) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact he)
      apply top_unique
      intro r _
      simpa using I.mul_mem_left r hone
    have hm : ∀ i, m i ≠ 0 := by
      intro i hi
      obtain ⟨p,hp,hs⟩ := rep []
      have hz : p = 0 := by
        ext e
        change p.coeff e = 0
        by_contra he
        exact (hs e he).2 i (by rw [hi]; exact fun _ => Nat.zero_le _)
      have h01 : (0 : MvPolynomial σ K ⧸ I) = 1 := by simpa [hz] using hp
      exact zero_ne_one h01
    refine quotientInitialNative64 I m hm (Fintype.card σ) ?_ (standardWordLowerNative68 I m ctrl)
    intro d
    apply standardWordUpperNative68
    intro w hw
    obtain ⟨p,hp,hs⟩ := rep w
    exact ⟨p,hp,fun e he => ⟨fun x => ((hs e he).1 x).trans hw,(hs e he).2⟩⟩

#print axioms standardQuotientDimNative68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


