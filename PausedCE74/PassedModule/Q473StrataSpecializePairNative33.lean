import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
noncomputable section

def pairNative33 {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) (a b : σ →₀ ℕ) :=
  monomial ((a ⊔ b) - a) (1 : R) * p -
  monomial ((a ⊔ b) - b) (1 : R) * q

theorem specializePairNative33 {R K σ ι : Type*} [CommRing R] [Field K] [Fintype ι]
    (f : R →+* K) (d : R) (g q : ι → MvPolynomial σ R)
    (m : ι → σ →₀ ℕ) (i j : ι) (L : Set (σ →₀ ℕ))
    (cert : C d * pairNative33 (g i) (g j) (m i) (m j) = ∑ t, q t * g t)
    (hd : f d ≠ 0)
    (bound : ∀ t n, n ∉ L → (q t * g t).coeff n = 0) :
    ∃ a : ι → MvPolynomial σ K,
      pairNative33 (MvPolynomial.map f (g i)) (MvPolynomial.map f (g j)) (m i) (m j) =
        ∑ t, a t * MvPolynomial.map f (g t) ∧
      ∀ t n, n ∉ L → (a t * MvPolynomial.map f (g t)).coeff n = 0 := by
  let a : ι → MvPolynomial σ K := fun t => C ((f d)⁻¹) * MvPolynomial.map f (q t)
  refine ⟨a,?_,?_⟩
  · have h := congrArg (MvPolynomial.map f) cert
    simp only [map_mul,MvPolynomial.map_C,map_sum,pairNative33,map_sub,
      MvPolynomial.map_monomial,map_one] at h
    let u := pairNative33 (MvPolynomial.map f (g i)) (MvPolynomial.map f (g j)) (m i) (m j)
    have hu : C (f d) * u = ∑ t, MvPolynomial.map f (q t) * MvPolynomial.map f (g t) := h
    calc
      u = C ((f d)⁻¹) * (C (f d) * u) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
      _ = ∑ t, a t * MvPolynomial.map f (g t) := by
        rw [hu,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        exact (mul_assoc _ _ _).symm
  · intro t n hn
    change ((C ((f d)⁻¹) * MvPolynomial.map f (q t)) * MvPolynomial.map f (g t)).coeff n = 0
    rw [mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, bound t n hn, map_zero, mul_zero]

#print axioms specializePairNative33
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

