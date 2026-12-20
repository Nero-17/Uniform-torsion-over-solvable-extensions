import Q473.ModelBridge.GeometricFactors
import Q473.Rank.CMCriterion

namespace Q473Plus.Lie.Primes
open Q473.ModelBridge Q473.Variety
variable {K : Type} [Field K] {A : AbelianVariety K}

/-- If the column multiplicity is one, the centre itself has full CM
degree. The geometric map in the witness contradicts CM exclusion. -/
theorem trace_factor_one_forces_cm_ce74 {g t s d : ℕ}
    (w : FactorWitness A g t s d) (hone : t * s = 1) :
    ¬ NoGeometricCMFactor A := by
  intro h
  obtain ⟨_, dim, excluded⟩ := (w.noCM h).dimensions
  have ht : t = 1 := Nat.eq_one_of_mul_eq_one_right hone
  have hs : s = 1 := Nat.eq_one_of_mul_eq_one_left hone
  apply excluded
  simpa only [ht, hs, one_pow, one_mul] using dim

/-- Bounds for the same copy numbers used in the trace tensor.
The upper bound uses divisibility of the simple factor's Betti number. -/
theorem trace_factor_bounds_ce74 {B : Type} {g : ℕ} {gX t s d : B → ℕ}
    (w : ∀ b, FactorWitness A (gX b) (t b) (s b) (d b))
    (h : NoGeometricCMFactor A) (le : ∀ b, gX b ≤ g) :
    ∀ b, 2 ≤ t b * s b ∧ t b * s b ≤ 2 * g := by
  intro b
  obtain ⟨hp, dim, excluded⟩ := ((w b).noCM h).dimensions
  have hd : t b * s b ∣ 2 * gX b := by
    refine ⟨s b * d b, ?_⟩
    rw [← dim, pow_two]
    ac_rfl
  have lower := Q473.Rank.multiplicity_gt_one_of_no_cm hp dim excluded
  exact ⟨lower, (Nat.le_of_dvd (by omega : 0 < 2 * gX b) hd).trans
    (Nat.mul_le_mul_left 2 (le b))⟩

#print axioms trace_factor_one_forces_cm_ce74
#print axioms trace_factor_bounds_ce74
end Q473Plus.Lie.Primes
