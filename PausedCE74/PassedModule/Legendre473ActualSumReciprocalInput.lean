import Legendre473ActualSumReciprocal

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [Algebra ℚ K]

private theorem tensor_pair_unit {A : Type} [CommRing A] [Algebra ℚ A]
    (p q : A →ₐ[ℚ] K) (z : A) (hs : p z + q z ≠ 0) :
    ∃ F : (A ⊗[ℚ] A) →ₐ[ℚ] K,
      (∀ r : A, F (r ⊗ₜ[ℚ] (1 : A)) = p r) ∧
      (∀ r : A, F ((1 : A) ⊗ₜ[ℚ] r) = q r) ∧
      IsUnit (F ((z ⊗ₜ[ℚ] (1 : A)) + ((1 : A) ⊗ₜ[ℚ] z))) := by
  let F : (A ⊗[ℚ] A) →ₐ[ℚ] K :=
    Algebra.TensorProduct.lift p q (fun r s => mul_comm (p r) (q s))
  have hl (r : A) : F (r ⊗ₜ[ℚ] (1 : A)) = p r := by simp [F]
  have hr (r : A) : F ((1 : A) ⊗ₜ[ℚ] r) = q r := by simp [F]
  refine ⟨F, hl, hr, ?_⟩
  rw [map_add, hl, hr]
  exact isUnit_iff_ne_zero.mpr hs

private theorem sum_away_lift {A : Type} [CommRing A] [Algebra ℚ A]
    (F : A →ₐ[ℚ] K) (z : A) (hu : IsUnit (F z)) :
    ∃ f : Localization.Away z →ₐ[ℚ] K,
      ∀ r : A, f (algebraMap A (Localization.Away z) r) = F r := by
  refine ⟨IsLocalization.Away.liftAlgHom z (show IsUnit (F z) from hu), fun r => ?_⟩
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] <;> rfl

theorem sum_input_lift (p q : Chart false →ₐ[ℚ] K)
    (hs : p (y false) + q (y false) ≠ 0) :
    ∃ f : sumPairOpen →ₐ[ℚ] K, f.comp left = p ∧ f.comp right = q := by
  obtain ⟨F, hl, hr, hunit⟩ := tensor_pair_unit p q (y false) hs
  have hu : IsUnit (F sumPairDen) := hunit
  obtain ⟨f, hf⟩ := sum_away_lift F sumPairDen hu
  refine ⟨f, ?_, ?_⟩
  · apply AlgHom.ext
    intro z
    exact (hf (sumPairLeft z)).trans (hl z)
  · apply AlgHom.ext
    intro z
    exact (hf (sumPairRight z)).trans (hr z)

theorem actual_sum_input (p q : FinitePoint K)
    (hs : p.val.2 + q.val.2 ≠ 0)
    (hD : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*
      ((p.val.2+q.val.2)*(cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0) :
    ∃ (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
      (hk : cubicDifference (a f) (b f)*k = 1)
      (he : (1+(4-a f-b f)*(t f k)^2)*e = 1),
      f.comp left = (finiteEquiv K).symm p ∧
      f.comp right = (finiteEquiv K).symm q ∧
      fieldChart (f.comp sumPairEval) = fieldChart (reciprocal f k e hk he) ∧
      ∀ plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget,
        (prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
          fieldChart (f.comp sumPairEval)) ↔
        (prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
          fieldChart (reciprocal f k e hk he)) := by
  have hx (r : FinitePoint K) : (finiteEquiv K).symm r (x false) = r.val.1 :=
    chartEval_x false _ _ (finitePoint_relation r)
  have hy (r : FinitePoint K) : (finiteEquiv K).symm r (y false) = r.val.2 :=
    chartEval_y false _ _ (finitePoint_relation r)
  obtain ⟨f, hl, hr⟩ := sum_input_lift ((finiteEquiv K).symm p)
    ((finiteEquiv K).symm q) (by rw [hy, hy]; exact hs)
  have ha : a f = p.val.1 := by
    change (f.comp left) (x false) = _
    rw [hl, hx]
  have hb : b f = q.val.1 := by
    change (f.comp right) (x false) = _
    rw [hr, hx]
  have hc : c f = p.val.2 := by
    change (f.comp left) (y false) = _
    rw [hl, hy]
  have hd : d f = q.val.2 := by
    change (f.comp right) (y false) = _
    rw [hr, hy]
  let k := (cubicDifference p.val.1 q.val.1)⁻¹
  let e := (1+(4-p.val.1-q.val.1)*((p.val.2+q.val.2)*k)^2)⁻¹
  have hk : cubicDifference (a f) (b f)*k = 1 := by
    rw [ha, hb]
    exact mul_inv_cancel₀ hD
  have he : (1+(4-a f-b f)*(t f k)^2)*e = 1 := by
    rw [t, ha, hb, hc, hd]
    exact mul_inv_cancel₀ hn
  refine ⟨f, k, e, hk, he, hl, hr, actual_sum_field f k e hk he, ?_⟩
  intro plus
  have h := actual_sum_plus f k e hk he plus
  rw [hl, hr] at h
  exact h

end Q473.Legendre473.SumOverlap

