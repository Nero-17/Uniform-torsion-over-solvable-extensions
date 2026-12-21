import Q473StrataInitialDimensionNative46
import Q473StrataGenericSeedNative44
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace

theorem initialFieldNative50 {σ ι : Type*} [Fintype σ] (K L : Type*) [Field K] [Field L]
    (m : ι → σ →₀ ℕ) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) =
    ringKrullDim (MvPolynomial σ L ⧸ initialSpanNative38 L m) := by
  rw [initialDimensionNative46 K m,initialDimensionNative46 L m]
  apply iSup_congr
  intro S
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add]

theorem initialSeedNative50 {R σ : Type*} [CommRing R] [NoetherianSpace (PrimeSpectrum R)] [Fintype σ]
    (I : ∀ x : PrimeSpectrum R, Ideal (MvPolynomial σ (FractionRing (R ⧸ x.asIdeal))))
    (seed : ∀ x : PrimeSpectrum R, ∃ (s : R ⧸ x.asIdeal) (n : ℕ) (m : Fin n → σ →₀ ℕ),
      s ≠ 0 ∧
      ∀ (y : PrimeSpectrum R) (h : x.asIdeal ≤ y.asIdeal),
        algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))
          (Ideal.Quotient.factor h s) ≠ 0 →
        ringKrullDim (MvPolynomial σ (FractionRing (R ⧸ y.asIdeal)) ⧸ I y) =
        ringKrullDim (MvPolynomial σ (FractionRing (R ⧸ y.asIdeal)) ⧸
          initialSpanNative38 (FractionRing (R ⧸ y.asIdeal)) m)) :
    ∃ p : Finset (Set (PrimeSpectrum R) × Set (PrimeSpectrum R)),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : PrimeSpectrum R, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2,
        ringKrullDim (MvPolynomial σ (FractionRing (R ⧸ b.asIdeal)) ⧸ I b) =
        ringKrullDim (MvPolynomial σ (FractionRing (R ⧸ c.asIdeal)) ⧸ I c)) := by
  apply genericSeedNative44 (fun x => ringKrullDim (MvPolynomial σ (FractionRing (R ⧸ x.asIdeal)) ⧸ I x))
  intro x
  obtain ⟨s,n,m,hs,same⟩ := seed x
  have hself : Ideal.Quotient.factor (show x.asIdeal ≤ x.asIdeal from le_rfl) s = s := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
    rfl
  have hx := same x le_rfl (by
    rw [hself]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs)
  refine ⟨s,hs,?_⟩
  intro y h hy
  exact (same y h hy).trans ((initialFieldNative50 _ _ m).trans hx.symm)

#print axioms initialSeedNative50
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
