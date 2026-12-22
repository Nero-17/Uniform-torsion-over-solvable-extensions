import Q473Plus.Effect.ConeTransform
import Q473Plus.Effect.SpanTransform

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l : ℕ}

theorem spanTest_cone_transform (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x)) :
    holds c (spanTest one (fun i => (a i).recode Formula.coeff (fun j => .var j.2))) x ↔
    holds c (spanTest one (fun i => (a i).recode Formula.coeff (fun j => .var j.2))) y := by
  have test (u : Fin p → Ω) (v : Fin r → Ω) :
      holds c (coneQuery one a) (Sum.elim u (fun j => v j.2)) ↔
      ∀ i, aeval v (((a i).recode Formula.coeff (fun j => .var j.2)).poly
        (familyCoeff c u)) = 0 := by
    rw [coneQuery, holds, matrixAll_spec]
    apply forall_congr'
    intro i
    rw [Test.holds, Formula.recode_eval (familyCoeff c u) c _ _ _ (by
      intro b; cases b <;> simp [familyCoeff, Formula.poly])]
    rw [Formula.recode_eval (familyCoeff c u) (familyCoeff c u) Formula.coeff
      (fun j : Fin 1 × Fin r => .var j.2) v (by intro b; simp [Formula.poly])]
    simp [Formula.poly]
  apply spanTest_transform c one _ x y f
  intro v
  rw [← test y (f v), ← test x v]
  have h : Function.uncurry (inFrame f (fun j : Fin 1 × Fin r => f v j.2)) =
      (fun j : Fin 1 × Fin r => v j.2) := by
    funext j
    change f.symm (f v) j.2 = v j.2
    rw [f.symm_apply_apply]
  exact (cone_transform c one a x y f eq (fun j => f v j.2)).trans (by rw [h])
end Q473Plus.Effect.Atlas.Query

