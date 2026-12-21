import Q473StrataCoordinateQuotientNative38
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem coordinateUpperNative42 {K σ ι : Type*} [Field K] [Fintype σ]
    (m : ι → σ →₀ ℕ) (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (sub : initialSpanNative38 K m ≤ P) :
    ∃ S : Finset σ, (∀ i, ¬ (m i).support ⊆ S) ∧
      (S.card : WithBot ℕ) ≤ standardRankNative33 m ∧
      ringKrullDim (MvPolynomial σ K ⧸ P) ≤ ringKrullDim (MvPolynomial ↥S K) := by
  classical
  obtain ⟨S,mem,avoid,rank⟩ := primeAvoidNative38 m P sub
  let φ := (Ideal.Quotient.mkₐ K P).comp (rename (Subtype.val : ↥S → σ))
  let ψ := coordinateProjectionNative38 K S
  have eq : φ.comp ψ = Ideal.Quotient.mkₐ K P := by
    ext x
    by_cases hx : x ∈ S
    · simp [φ,ψ,coordinateProjectionNative38,hx]
    · have hP : (X x : MvPolynomial σ K) ∈ P := by
        by_contra h
        exact hx ((mem x).mpr h)
      have hz : Ideal.Quotient.mkₐ K P (X x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hP
      simp [ψ,coordinateProjectionNative38,hx,hz]
  refine ⟨S,avoid,rank,ringKrullDim_le_of_surjective φ.toRingHom ?_⟩
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨ψ p,DFunLike.congr_fun eq p⟩

#print axioms coordinateUpperNative42
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
