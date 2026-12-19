import Q473Plus.Effect.HeightPair
namespace Q473Plus.Effect
open Atlas
variable {K S J L : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l : ℕ}
    (H : Fin l → S × (∀ j, A j))

theorem ratio_point (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l)
    (hn : (H q).1 ≠ 0) (j : J) (v : A j →ₐ[K] L) (hv : v ((H q).2 j) ≠ 0) :
    ∃ R : Subalgebra K S, ∃ w : R →ₐ[K] L, ∃ hj : A j ≤ R,
      w.comp (Subalgebra.inclusion hj) = v ∧
      ∀ i, ∃ a : R, a.val = (H i).1 / (H q).1 ∧ w a = v ((H i).2 j) / v ((H q).2 j) := by
  let u := (H q).2 j
  let R := openRing (A j) u
  let hj := open_le (A j) u
  obtain ⟨w,hw⟩ := point_extension (A j) u v hv
  refine ⟨R,w,hj,AlgHom.ext hw,?_⟩
  intro i
  let z : R := ⟨(u.val)⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let a := Subalgebra.inclusion hj ((H i).2 j) * z
  have nu : u.val ≠ 0 := by
    intro bad
    exact hv (by rw [show (H q).2 j = 0 from Subtype.ext bad,map_zero])
  have e : a * Subalgebra.inclusion hj u = Subalgebra.inclusion hj ((H i).2 j) := by
    apply Subtype.ext
    change ((H i).2 j : S) * (u.val)⁻¹ * u.val = _
    rw [mul_assoc,inv_mul_cancel₀ nu,mul_one]
    rfl
  refine ⟨a,?_,?_⟩
  · change ((H i).2 j : S) * (((H q).2 j : S))⁻¹ = _
    rw [section_value_generic A h t _ _ (hh i),section_value_generic A h t _ _ (hh q),
      ← div_eq_mul_inv,mul_div_mul_right _ _ (show chartFactor h t (1,0) j ≠ 0 from Units.ne_zero _)]
  · apply (eq_div_iff hv).mpr
    rw [← hw,← hw,← map_mul]
    exact congrArg w e

theorem ratio_expression (x : Fin l → S) (y : Fin l → L) (R : Subalgebra K S)
    (v : R →ₐ[K] L) (rep : ∀ i, ∃ a : R, a.val = x i ∧ v a = y i)
    (p : Formula K (Fin l)) :
    ∃ a : R, a.val = chartExpression x p ∧ v a = chartExpression y p := by
  choose a ha hv using rep
  refine ⟨chartExpression a p,?_,?_⟩
  · exact (expression_map R.val a p).trans (by rw [show (fun i => R.val (a i)) = x from funext ha])
  · rw [expression_map,show (fun i => v (a i)) = y from funext hv]
end Q473Plus.Effect
