import Legendre473InversePrincipalCover
noncomputable section
namespace Q473.Legendre473

def kummerBranchDen473 (a : ℚ) : Chart false :=
  cubicDifference (x false) (algebraMap ℚ (Chart false) a)

theorem kummerBranchHit473 {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (p : Chart false →ₐ[ℚ] K) (a : ℚ) (ha : a = 0 ∨ a = 1 ∨ a = 3)
    (hx : p (x false) = algebraMap ℚ K a) :
    IsUnit (p (kummerBranchDen473 a)) := by
  rcases ha with rfl | rfl | rfl <;>
    norm_num [kummerBranchDen473, cubicDifference, hx, isUnit_iff_ne_zero]

theorem kummerFiniteChartFactor473 (a : ℚ) (ha : a = 0 ∨ a = 1 ∨ a = 3) :
    y false ^ 2 = (x false - algebraMap ℚ (Chart false) a) * kummerBranchDen473 a := by
  have h : y false ^ 2 = x false * (x false - 1) * (x false - 3) := by
    have he := chart_equation false
    unfold x y
    simp [equation] at he
    first | exact he | linear_combination he | linear_combination -he
  rw [h]
  rcases ha with rfl | rfl | rfl <;> simp [kummerBranchDen473, cubicDifference] <;> ring

theorem kummerBranchLocalUnit473 (a : ℚ) (ha : a = 0 ∨ a = 1 ∨ a = 3) :
    let ι := algebraMap (Chart false) (Localization.Away (kummerBranchDen473 a))
    ∃ u : (Localization.Away (kummerBranchDen473 a))ˣ,
      ι (kummerBranchDen473 a) * ↑u = 1 ∧
      ι (x false - algebraMap ℚ (Chart false) a) = ι (y false)^2 * ↑u := by
  intro ι
  let v := IsLocalization.Away.invSelf
    (S := Localization.Away (kummerBranchDen473 a)) (kummerBranchDen473 a)
  have hv : ι (kummerBranchDen473 a) * v = 1 :=
    IsLocalization.Away.mul_invSelf (S := Localization.Away (kummerBranchDen473 a))
      (kummerBranchDen473 a)
  refine ⟨⟨v, ι (kummerBranchDen473 a), (mul_comm _ _).trans hv, hv⟩, hv, ?_⟩
  change ι (x false - algebraMap ℚ (Chart false) a) = ι (y false)^2 * v
  rw [← map_pow, kummerFiniteChartFactor473 a ha, map_mul, mul_assoc, hv, mul_one]

end Q473.Legendre473