import Q473StrataClearedSpanNative32
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem principalSpanNative32 {R σ ι κ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [Fintype κ] (p : ι → MvPolynomial σ R) (g : κ → MvPolynomial σ R)
    (lead : R) (hl : lead ≠ 0)
    (forward : ∀ i, ∃ (d : R) (q : κ → MvPolynomial σ R),
      C d * p i = ∑ k, q k * g k ∧ d ≠ 0)
    (backward : ∀ k, ∃ (d : R) (q : ι → MvPolynomial σ R),
      C d * g k = ∑ i, q i * p i ∧ d ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ {S : Type*} [Field S] (f : R →+* S), f s ≠ 0 →
      f lead ≠ 0 ∧ Ideal.span (Set.range (fun i => MvPolynomial.map f (p i))) =
        Ideal.span (Set.range (fun k => MvPolynomial.map f (g k))) := by
  classical
  choose d q h using forward
  choose e r j using backward
  refine ⟨lead * ((∏ i, d i) * ∏ k, e k),
    mul_ne_zero hl (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (h i).2)
      (Finset.prod_ne_zero_iff.mpr fun k _ => (j k).2)),?_⟩
  intro S inst f hf
  rw [map_mul,map_mul,map_prod,map_prod] at hf
  have hd : (∏ i, f (d i)) ≠ 0 := fun he => hf (by rw [he,zero_mul,mul_zero])
  have he : (∏ k, f (e k)) ≠ 0 := fun hz => hf (by rw [hz,mul_zero,mul_zero])
  refine ⟨fun hz => hf (by rw [hz,zero_mul]),clearedSpanNative32 f p g ?_ ?_⟩
  · exact fun i => ⟨d i,q i,(h i).1,Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)⟩
  · exact fun k => ⟨e k,r k,(j k).1,Finset.prod_ne_zero_iff.mp he k (Finset.mem_univ k)⟩

#print axioms principalSpanNative32
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
