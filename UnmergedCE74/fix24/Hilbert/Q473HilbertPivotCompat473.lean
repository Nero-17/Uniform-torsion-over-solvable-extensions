import HilbertLineScheme
namespace Q473Plus.Effect.Payload.HilbertParameterCode.PivotCompat473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ}

noncomputable def pivotTransition (k : Fin m) (z : Fin m → L) : Fin m → L :=
  fun i => z i / z k

theorem pivotTransition_overlap (j k : Fin m) (v : Fin m → L) (hj : v j ≠ 0) :
    pivotTransition k (pivotTransition j v) = pivotTransition k v := by
  funext i
  change (v i / v j) / (v k / v j) = v i / v k
  rw [div_eq_mul_inv (v i) (v j), div_eq_mul_inv (v k) (v j)]
  exact mul_div_mul_right _ _ (inv_ne_zero hj)

theorem pivotTransition_eval (j k : Fin m) (v : Fin m → L)
    (hj : v j ≠ 0) (hk : v k ≠ 0) :
    pivotPoint K k (pivotTransition k (pivotTransition j v)) = pivotPoint K k v := by
  rw [pivotTransition_overlap j k v hj]
  unfold pivotTransition
  simp only [div_eq_mul_inv]
  apply pivotPoint_scale
  exact inv_ne_zero hk

end Q473Plus.Effect.Payload.HilbertParameterCode.PivotCompat473
