import HilbertLineScheme
namespace Q473Plus.Effect.Payload.HilbertParameterCode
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

theorem pivotPoint_of_minor (k : Fin m) (v w : Fin m → L)
    (hv : v k ≠ 0) (hw : w k ≠ 0)
    (h : ∀ i, v i * w k = w i * v k) :
    pivotPoint K k v = pivotPoint K k w := by
  have e : (fun i : {i : Fin m // i ≠ k} => v i.val / v k) =
      (fun i : {i : Fin m // i ≠ k} => w i.val / w k) := by
    funext i
    exact (div_eq_div_iff hv hw).mpr (h i.val)
  unfold pivotPoint
  rw [e]

end Q473Plus.Effect.Payload.HilbertParameterCode


