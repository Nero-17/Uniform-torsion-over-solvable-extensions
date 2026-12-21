import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem clearedMemberNative32 {R S σ ι : Type*} [CommRing R] [Field S] [Fintype ι]
    (f : R →+* S) (d : R) (p : MvPolynomial σ R)
    (q g : ι → MvPolynomial σ R)
    (cert : C d * p = ∑ i, q i * g i)
    (hd : f d ≠ 0) :
    MvPolynomial.map f p ∈ Ideal.span (Set.range (fun i => MvPolynomial.map f (g i))) := by
  let I := Ideal.span (Set.range (fun i => MvPolynomial.map f (g i)))
  have h : C (f d) * MvPolynomial.map f p ∈ I := by
    have eq := congrArg (MvPolynomial.map f) cert
    simp only [map_mul, MvPolynomial.map_C, map_sum] at eq
    rw [eq]
    exact I.sum_mem (fun i _ => I.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩))
  have h' := I.mul_mem_left (C ((f d)⁻¹)) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at h'
  exact h'

theorem clearedSpanNative32 {R S σ ι κ : Type*} [CommRing R] [Field S]
    [Fintype ι] [Fintype κ] (f : R →+* S)
    (p : ι → MvPolynomial σ R) (g : κ → MvPolynomial σ R)
    (forward : ∀ i, ∃ (d : R) (q : κ → MvPolynomial σ R),
      C d * p i = ∑ k, q k * g k ∧ f d ≠ 0)
    (backward : ∀ k, ∃ (d : R) (q : ι → MvPolynomial σ R),
      C d * g k = ∑ i, q i * p i ∧ f d ≠ 0) :
    Ideal.span (Set.range (fun i => MvPolynomial.map f (p i))) =
      Ideal.span (Set.range (fun k => MvPolynomial.map f (g k))) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨d,q,cert,hd⟩ := forward i
    exact clearedMemberNative32 f d (p i) q g cert hd
  · apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨d,q,cert,hd⟩ := backward k
    exact clearedMemberNative32 f d (g k) q p cert hd

#print axioms clearedSpanNative32
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
