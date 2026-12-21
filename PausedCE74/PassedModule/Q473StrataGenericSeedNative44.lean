import Q473StrataLiftedSeedNative42
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace

theorem genericSeedNative44 {R α : Type*} [CommRing R] [NoetherianSpace (PrimeSpectrum R)]
    (dim : PrimeSpectrum R → α)
    (seed : ∀ x : PrimeSpectrum R,
      ∃ s : R ⧸ x.asIdeal, s ≠ 0 ∧
      ∀ (y : PrimeSpectrum R) (h : x.asIdeal ≤ y.asIdeal),
        algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))
          (Ideal.Quotient.factor h s) ≠ 0 → dim y = dim x) :
    ∃ p : Finset (Set (PrimeSpectrum R) × Set (PrimeSpectrum R)),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : PrimeSpectrum R, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c) := by
  apply liftedSeedNative42 dim
  intro Z hz hirr
  let x := hirr.genericPoint
  have eq : closure ({x} : Set (PrimeSpectrum R)) = Z := hirr.closure_genericPoint hz
  refine ⟨x,eq.le (subset_closure (Set.mem_singleton _)),?_,seed x⟩
  intro y hy r hr
  by_contra hn
  have mem : y ∈ closure ({x} : Set (PrimeSpectrum R)) := eq.ge hy
  obtain ⟨z,hz',he⟩ := mem_closure_iff.mp mem (PrimeSpectrum.basicOpen r)
    (PrimeSpectrum.basicOpen r).isOpen hn
  have e : z = x := he
  subst z
  exact hz' hr

#print axioms genericSeedNative44
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
