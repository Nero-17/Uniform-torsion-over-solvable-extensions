import Q473HilbertPrimeDenominator
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertSaturatedElimination473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    (f : MvPolynomial (Fin d) K →ₐ[K] R) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp f) ↔
      ∀ q, (∃ n : ℕ, g ^ n * f q ∈ I) → q = 0 := by
  rw [hilbertQuotientElimination473]
  constructor
  · rintro h q ⟨n, hn⟩
    exact h q ((hilbertPrimeDenominator473 I g hg (f q) n).mp hn)
  · intro h q hq
    exact h q ⟨0, (hilbertPrimeDenominator473 I g hg (f q) 0).mpr hq⟩

end Q473Plus.Effect.Payload
