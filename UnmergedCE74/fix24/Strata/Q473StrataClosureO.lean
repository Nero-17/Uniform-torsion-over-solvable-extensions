import Q473StrataClosureN
import Q473StrataOpenO

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory PrimeSpectrum
open Q473Plus.Effect.FiniteProof.Strat22

theorem smoothPrincipalDenominator21 {R : Type} [CommRing R] [IsDomain R]
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation f] (η : PrimeSpectrum R)
    (hη : η.asIdeal = ⊥)
    (generic : ∀ U : Set (PrimeSpectrum R), IsOpen U → U.Nonempty → η ∈ U)
    (aboveBase : ∀ x : X, f x = η → x ∈ f.smoothLocus)
    (pieces : ∃ p : Finset (Set (PrimeSpectrum R) × Set (PrimeSpectrum R)),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
        f '' (f.smoothLocus : Set X)ᶜ = ⋃ i ∈ p, i.1 ∩ i.2)
    (d : η.asIdeal.primeCompl) :
    ∃ c : R, η ∈ PrimeSpectrum.basicOpen (c * d.val) ∧
      (∀ x : X, f x ∈ PrimeSpectrum.basicOpen (c * d.val) → x ∈ f.smoothLocus) ∧
      ∀ y : PrimeSpectrum R, y ∈ PrimeSpectrum.basicOpen (c * d.val) →
        IsUnit (algebraMap R (Localization.AtPrime y.asIdeal) d.val) := by
  obtain ⟨V,ho,hm,hv,_⟩ := largestSmoothBaseOpen21 f η generic aboveBase pieces
  have avoid : η ∉ closure (f '' (f.smoothLocus : Set X)ᶜ) := by
    have sub : f '' (f.smoothLocus : Set X)ᶜ ⊆ Vᶜ := by
      rintro _ ⟨x,hx,rfl⟩ h
      exact hx (hv h)
    exact fun h => closure_minimal sub ho.isClosed_compl h hm
  obtain ⟨W,c,_,_,hw,_,hgen,hsub,units⟩ :=
    genericLocalDenominator21 (R := R) (X := ↥X) (fun x => f x)
      (f.smoothLocus : Set X) η hη avoid d
  exact ⟨c,hgen,fun x hx => hw (hsub hx),units⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

