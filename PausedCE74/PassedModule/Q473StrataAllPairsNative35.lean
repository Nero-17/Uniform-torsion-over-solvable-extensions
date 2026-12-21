import Q473StrataSpecializePairNative33
import Q473StrataPrincipalSpanNative32
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem allPairsNative35 {R σ ι κ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [Fintype κ] (p : κ → MvPolynomial σ R) (g : ι → MvPolynomial σ R)
    (lead : R) (hl : lead ≠ 0) (m : ι → σ →₀ ℕ)
    (L : ι → ι → Set (σ →₀ ℕ))
    (forward : ∀ k, ∃ (d : R) (q : ι → MvPolynomial σ R),
      C d * p k = ∑ i, q i * g i ∧ d ≠ 0)
    (backward : ∀ i, ∃ (d : R) (q : κ → MvPolynomial σ R),
      C d * g i = ∑ k, q k * p k ∧ d ≠ 0)
    (pairs : ∀ i j, ∃ (d : R) (q : ι → MvPolynomial σ R), d ≠ 0 ∧
        C d * pairNative33 (g i) (g j) (m i) (m j) = ∑ t, q t * g t ∧
        ∀ t n, n ∉ L i j → (q t * g t).coeff n = 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ {S : Type*} [Field S] (f : R →+* S), f s ≠ 0 →
      f lead ≠ 0 ∧ Ideal.span (Set.range (fun k => MvPolynomial.map f (p k))) =
        Ideal.span (Set.range (fun i => MvPolynomial.map f (g i))) ∧
      ∀ i j, ∃ a : ι → MvPolynomial σ S,
        pairNative33 (MvPolynomial.map f (g i)) (MvPolynomial.map f (g j)) (m i) (m j) =
          ∑ t, a t * MvPolynomial.map f (g t) ∧
        ∀ t n, n ∉ L i j → (a t * MvPolynomial.map f (g t)).coeff n = 0 := by
  classical
  obtain ⟨u,hu,span⟩ := principalSpanNative32 p g lead hl forward backward
  choose d q h using pairs
  refine ⟨u * ∏ i, ∏ j, d i j, mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (h i j).1),?_⟩
  intro S inst f hf
  simp only [map_mul,map_prod] at hf
  have fu : f u ≠ 0 := fun hz => hf (by rw [hz,zero_mul])
  have prod : (∏ i, ∏ j, f (d i j)) ≠ 0 := fun hz => hf (by rw [hz,mul_zero])
  refine ⟨(span f fu).1,(span f fu).2,?_⟩
  intro i j
  have hi := Finset.prod_ne_zero_iff.mp prod i (Finset.mem_univ i)
  exact specializePairNative33 f (d i j) g (q i j) m i j (L i j) (h i j).2.1
    (Finset.prod_ne_zero_iff.mp hi j (Finset.mem_univ j)) (h i j).2.2

#print axioms allPairsNative35
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
