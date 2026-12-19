import Q473.Variety.CM
import Q473.Rank.CMCriterion

/-! A represented central order on a simple factor detects the CM exception.
The module used here is the integral order, whose rank is the field degree. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety

variable {K : Type} [Field K]

theorem simpleCM_of_order {B : AbelianVariety K} (simple : SimpleOverClosure B)
    {R : Type*} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (act : R →+* AddMonoid.End (B.sections (CMBasePoint K)))
    (faithful : Function.Injective act)
    (geom : ∀ r : R, RepresentedHom B B (𝟙 _) (act r))
    (rank : Module.finrank ℤ R = 2 * B.dim) : SimpleCM B := by
  let basis := (Module.finBasis ℤ R).reindex (finCongr rank)
  refine ⟨simple, fun i => act (basis i), fun i => geom _, ?_, ?_⟩
  · intro i j
    exact (Commute.all (basis i) (basis j)).map act
  · exact basis.linearIndependent.map' act.toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.mpr faithful)

theorem center_rank_ne_of_nonzero_factor {A : AbelianVariety K}
    (h : NoGeometricCMFactor A) {B : AbelianVariety (AlgebraicClosure K)}
    (simple : SimpleOverClosure B)
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+
      A.sections (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K))))))
    (rep : RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f) (nonzero : f ≠ 0)
    {R : Type*} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (act : R →+* AddMonoid.End (B.sections (CMBasePoint (AlgebraicClosure K))))
    (faithful : Function.Injective act)
    (geom : ∀ r : R, RepresentedHom B B (𝟙 _) (act r)) :
    Module.finrank ℤ R ≠ 2 * B.dim := by
  intro rank
  exact nonzero (h B (simpleCM_of_order simple act faithful geom rank) f rep)

end Q473.Variety
