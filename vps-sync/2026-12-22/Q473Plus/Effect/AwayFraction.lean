import Mathlib
namespace Q473Plus.Effect

theorem away_fraction {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (r : R) (u : Localization.Away r →+* K)
    (hu : Function.Injective u)
    (comp : u.comp (algebraMap R (Localization.Away r)) = algebraMap R K) :
    letI := u.toAlgebra
    IsFractionRing (Localization.Away r) K := by
  letI := u.toAlgebra
  letI : IsDomain (Localization.Away r) := Function.Injective.isDomain u hu
  let l : FractionRing (Localization.Away r) →ₐ[Localization.Away r] K :=
    { IsFractionRing.lift (g := u) hu with
      commutes' := fun x => IsFractionRing.lift_algebraMap (g := u) hu x }
  have base (x : R) :
      l (algebraMap (Localization.Away r) _ (algebraMap R (Localization.Away r) x)) =
        algebraMap R K x :=
    (l.commutes _).trans (DFunLike.congr_fun comp x)
  have onto : Function.Surjective l := by
    intro y
    obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective R y
    refine ⟨algebraMap (Localization.Away r) _ (algebraMap R _ a) /
      algebraMap (Localization.Away r) _ (algebraMap R _ b), ?_⟩
    rw [map_div₀,base,base,hab]
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective l ⟨l.injective,onto⟩)
#print axioms away_fraction
end Q473Plus.Effect
