import Legendre473SumDiagonalSpec

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_diagonal_lift (f : sumPairOpen →ₐ[ℚ] K)
    (h : ∀ t, f (sumDiagIn (sumPairLeft t)) = f (sumDiagIn (sumPairRight t))) :
    ∃ g : TangentRing →ₐ[ℚ] K,
      (∀ t, f (sumDiagIn (sumPairLeft t)) = g (tangentChartMap t)) ∧
      (∀ t, f (sumDiagIn (sumPairRight t)) = g (tangentChartMap t)) ∧
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ sumPairOpenMorphism =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ diagonalTangentMorphism) ∧
      finiteEvalPoint (f.comp sumPairEval) =
        finiteEvalPoint (g.comp tangentChartMap) + finiteEvalPoint (g.comp tangentChartMap) := by
  let p := f.comp (sumDiagIn.comp sumPairLeft)
  let j := IsLocalization.Away.invSelf (S := sumPairOpen) sumPairDen
  have hj : sumDiagIn (sumPairLeft (y false) + sumPairRight (y false)) * j = 1 :=
    IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen
  rw [map_add] at hj
  have hu : IsUnit (p (2 * y false)) := by
    have hi : p (2 * y false) * f j = 1 := by
      rw [map_mul, map_ofNat, two_mul]
      change (f (sumDiagIn (sumPairLeft (y false))) +
        f (sumDiagIn (sumPairLeft (y false)))) * f j = 1
      simpa only [map_mul, map_add, map_one, ← h] using congrArg f hj
    exact ⟨⟨_, f j, hi, (mul_comm _ _).trans hi⟩, rfl⟩
  let g : TangentRing →ₐ[ℚ] K := IsLocalization.Away.liftAlgHom (2 * y false) hu
  have hl : ∀ t, f (sumDiagIn (sumPairLeft t)) = g (tangentChartMap t) := by
    intro t
    change p t = IsLocalization.Away.liftAlgHom (2 * y false) hu
      (algebraMap (Chart false) TangentRing t)
    rw [IsLocalization.Away.liftAlgHom_apply]
    simp
  have hr : ∀ t, f (sumDiagIn (sumPairRight t)) = g (tangentChartMap t) :=
    fun t => (h t).symm.trans (hl t)
  exact ⟨g, hl, hr, sum_diagonal_spec_point f g hl hr⟩

theorem actual_diagonal_add (f : sumPairOpen →ₐ[ℚ] K)
    (h : ∀ t, f (sumDiagIn (sumPairLeft t)) = f (sumDiagIn (sumPairRight t))) :
    finiteEvalPoint (f.comp sumPairEval) =
      finiteEvalPoint (f.comp (sumDiagIn.comp sumPairLeft)) +
      finiteEvalPoint (f.comp (sumDiagIn.comp sumPairRight)) := by
  obtain ⟨g, hl, hr, _, he⟩ := actual_diagonal_lift f h
  have h₁ : f.comp (sumDiagIn.comp sumPairLeft) = g.comp tangentChartMap :=
    AlgHom.ext hl
  have h₂ : f.comp (sumDiagIn.comp sumPairRight) = g.comp tangentChartMap :=
    AlgHom.ext hr
  rw [h₁, h₂]
  exact he

end Q473.Legendre473
