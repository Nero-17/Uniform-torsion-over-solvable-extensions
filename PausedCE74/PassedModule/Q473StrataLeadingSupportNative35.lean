import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem leadingSupportNative35 {R S σ ι : Type*} [CommRing R] [Field S]
    (f : R →+* S) (g : ι → MvPolynomial σ R) (lead : R) (m : ι → σ →₀ ℕ)
    (below : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (hl : f lead ≠ 0) (leadCoeff : ∀ i, (g i).coeff (m i) = lead)
    (strict : ∀ i n, (g i).coeff n ≠ 0 → n ≠ m i → below n (m i)) :
    ∀ i, (MvPolynomial.map f (g i)).coeff (m i) = f lead ∧
      (MvPolynomial.map f (g i)).coeff (m i) ≠ 0 ∧
      ∀ n, (MvPolynomial.map f (g i)).coeff n ≠ 0 → n ≠ m i → below n (m i) := by
  intro i
  have eq : (MvPolynomial.map f (g i)).coeff (m i) = f lead := by
    rw [MvPolynomial.coeff_map,leadCoeff]
  refine ⟨eq,by rw [eq]; exact hl,?_⟩
  intro n hn ne
  refine strict i n ?_ ne
  intro hz
  exact hn (by rw [MvPolynomial.coeff_map,hz,map_zero])

#print axioms leadingSupportNative35
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
