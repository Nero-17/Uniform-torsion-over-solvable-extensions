import Legendre473ChartPairSecantCover

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

private theorem secantLiftAtField473 {X : Scheme.{0}} (cover : X.OpenCover.{0})
    {K : Type} [Field K] (u : Spec (.of K) ⟶ X) :
    ∃ i, ∃ a : Spec (.of K) ⟶ cover.X i, a ≫ cover.f i = u := by
  obtain ⟨i, y, hy⟩ := cover.exists_eq (u (default : PrimeSpectrum K))
  have hr : Set.range u ⊆ Set.range (cover.f i) := by
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum K at p
    rw [Subsingleton.elim p (default : PrimeSpectrum K)]
    exact ⟨y, by first | exact hy | exact hy.symm⟩
  exact ⟨i, IsOpenImmersion.lift (cover.f i) u hr,
    IsOpenImmersion.lift_fac (cover.f i) u hr⟩

theorem chartSecantFieldLift473 (b c : Bool) {K : Type} [Field K]
    (u : Spec (.of K) ⟶ Spec (CommRingCat.of (Chart b ⊗[ℚ] Chart c))) :
    ∃ i, ∃ a : Spec (.of K) ⟶ (chartPairSecantCover b c).X i,
      a ≫ (chartPairSecantCover b c).f i = u :=
  secantLiftAtField473 (chartPairSecantCover b c) (K := K) u

theorem finiteSecantFieldLift473 {K : Type} [Field K]
    (u : Spec (.of K) ⟶ Spec (CommRingCat.of (Chart false ⊗[ℚ] Chart false))) :
    ∃ i, ∃ a : Spec (.of K) ⟶ finitePairSecantCover.X i,
      a ≫ finitePairSecantCover.f i = u :=
  chartSecantFieldLift473 false false (K := K) u

end Q473.Legendre473
