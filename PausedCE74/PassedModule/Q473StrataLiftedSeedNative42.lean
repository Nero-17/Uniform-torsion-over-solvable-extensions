import Q473StrataPrincipalDimStrataNative31
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

open TopologicalSpace
theorem liftedSeedNative42 {R α : Type*} [CommRing R] [NoetherianSpace (PrimeSpectrum R)]
    (dim : PrimeSpectrum R → α)
    (seed : ∀ Z : Set (PrimeSpectrum R), IsClosed Z → IsIrreducible Z →
      ∃ x : PrimeSpectrum R, x ∈ Z ∧ (∀ y ∈ Z, x.asIdeal ≤ y.asIdeal) ∧
      ∃ s : R ⧸ x.asIdeal, s ≠ 0 ∧
      ∀ (y : PrimeSpectrum R) (h : x.asIdeal ≤ y.asIdeal),
        algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))
          (Ideal.Quotient.factor h s) ≠ 0 → dim y = dim x) :
    ∃ p : Finset (Set (PrimeSpectrum R) × Set (PrimeSpectrum R)),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : PrimeSpectrum R, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c) := by
  classical
  apply principalDimStrataNative31 dim
  intro Z hz irr
  obtain ⟨x,hx,below,s,hs,stable⟩ := seed Z hz irr
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨x,{r},hx,?_,?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact fun hr => hs (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  · intro y hy avoid
    apply stable y (below y hy)
    apply (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ y.asIdeal)
      (FractionRing (R ⧸ y.asIdeal)))).mpr
    change Ideal.Quotient.mk y.asIdeal r ≠ 0
    exact fun h => avoid r (Finset.mem_singleton_self r) (Ideal.Quotient.eq_zero_iff_mem.mp h)

#print axioms liftedSeedNative42
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

