import Mathlib

namespace Q473.CE74.Chart1169
open MvPolynomial

variable {A K σ ι : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (f : ι → MvPolynomial σ A)

theorem specialize_power (n : ℕ) :
    Ideal.map (MvPolynomial.map φ) ((Ideal.span (Set.range f)) ^ n) =
      (Ideal.span (Set.range (fun i => MvPolynomial.map φ (f i)))) ^ n := by
  simp only [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, Function.comp_def]

theorem specialize_principal (n : ℕ) (h : MvPolynomial σ A)
    (eq : (Ideal.span (Set.range f)) ^ n = Ideal.span {h}) :
    (Ideal.span (Set.range (fun i => MvPolynomial.map φ (f i)))) ^ n =
      Ideal.span {MvPolynomial.map φ h} := by
  rw [← specialize_power φ f n, eq, Ideal.map_span, Set.image_singleton]

theorem specialize_hyperplane (N : ℕ) (s : Finset σ) (a : σ → A) (c : A)
    (eq : (Ideal.span (Set.range f)) ^ (2 * N) =
      Ideal.span {C c + ∑ j ∈ s, C (a j) * X j}) :
    (Ideal.span (Set.range (fun i => MvPolynomial.map φ (f i)))) ^ (2 * N) =
      Ideal.span {C (φ c) + ∑ j ∈ s, C (φ (a j)) * X j} := by
  simpa only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    using specialize_principal φ f (2 * N) _ eq

#print axioms specialize_power
#print axioms specialize_principal
#print axioms specialize_hyperplane
end Q473.CE74.Chart1169
