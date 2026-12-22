import Q473Plus.Effect.FormulaJacobian
import Q473Plus.Effect.DetFormula
import Q473Plus.Effect.ChartRelation
import Q473Plus.Effect.ChartQuant

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t r p m : ℕ}

def stdPartial [DecidableEq I] (one : R) (i : I) : Formula R I → Formula R I
  | .coeff _ => .sub (.coeff one) (.coeff one)
  | .var j => if i = j then .coeff one else .sub (.coeff one) (.coeff one)
  | .sub a b => .sub (stdPartial one i a) (stdPartial one i b)
  | .add a b => .add (stdPartial one i a) (stdPartial one i b)
  | .mul a b => .add (.mul a (stdPartial one i b)) (.mul b (stdPartial one i a))

theorem stdPartial_poly [DecidableEq I] (c : R → k) (one : R) (hc : c one = 1)
    (i : I) (a : Formula R I) :
    (stdPartial one i a).poly c = pderiv i (a.poly c) := by
  induction a with
  | var j =>
    by_cases h : i = j <;> simp [stdPartial, Formula.poly, pderiv_X, Pi.single_apply, h, hc, eq_comm]
  | _ => simp_all [stdPartial, Formula.poly, smul_eq_mul, add_comm]

private def jacSign (one : R) : ℕ → Formula R I
  | 0 => .coeff one
  | n+1 => .sub (.sub (.coeff one) (.coeff one)) (jacSign one n)

private theorem jacSign_eval (c : R → k) (one : R) (hc : c one = 1) (u : I → Ω) (n : ℕ) :
    aeval u ((jacSign one n).poly c) = (-1 : Ω)^n := by
  induction n <;> simp_all [jacSign,Formula.poly,pow_succ]

def jacDet (one : R) : {m : ℕ} → Matrix (Fin m) (Fin m) (Formula R I) → Formula R I
  | 0, _ => .coeff one
  | m+1, M => matrixSum one fun j : Fin (m+1) =>
    .mul (.mul (jacSign one j.val) (M 0 j)) (jacDet one (M.submatrix Fin.succ j.succAbove))

theorem jacDet_eval (c : R → k) (one : R) (hc : c one = 1) (u : I → Ω)
    (M : Matrix (Fin m) (Fin m) (Formula R I)) :
    aeval u ((jacDet one M).poly c) =
      (M.map (fun b => aeval u (b.poly c))).det := by
  induction m with
  | zero => simp [jacDet,Formula.poly,hc]
  | succ m ih =>
    rw [jacDet,matrixSum_spec,Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Formula.poly,map_mul,jacSign_eval c one hc,ih] <;> rfl

def jacMinor (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (rows : Fin m → Fin t) (cols : Fin m → Fin r) : Formula R (Fin r ⊕ Fin p) :=
  (jacDet (.inl one : R ⊕ Fin p) (Matrix.of fun i j =>
    stdPartial (.inl one) (0,cols j) (g (rows i)))).recode
    (Sum.elim Formula.coeff (fun j => .var (.inr j))) (fun j => .var (.inl j.2))

theorem jacMinor_eval (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (x : Fin p → Ω) (u : Fin r → Ω) (rows : Fin m → Fin t) (cols : Fin m → Fin r) :
    aeval (Sum.elim u x) ((jacMinor one g rows cols).poly c) =
      (Matrix.of fun i j => aeval (fun z : Fin 1 × Fin r => u z.2)
        (pderiv (0,cols j) ((g (rows i)).poly (familyCoeff c x)))).det := by
  have ho : familyCoeff c x (.inl one) = 1 := by simp [familyCoeff,hc]
  rw [jacMinor, Formula.recode_eval (familyCoeff c x) c _ _ _ (by
    intro b; cases b <;> simp [Formula.poly,familyCoeff]), jacDet_eval _ _ ho]
  congr 1
  ext i j
  simp [Matrix.map_apply,Formula.poly,stdPartial_poly _ _ ho]

def jacChoices (one : R) (f : (Fin m → Fin t) → Query R I) : Query R I :=
  chartAny one fun i : Fin (t ^ m) => f (finFunctionFinEquiv.symm i)

theorem jacChoices_spec (c : R → k) (one : R)
    (f : (Fin m → Fin t) → Query R I) (x : I → Ω) :
    holds c (jacChoices one f) x ↔ ∃ u, holds c (f u) x := by
  rw [jacChoices,chartAny_spec]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,h⟩
  · rintro ⟨u,h⟩
    exact ⟨finFunctionFinEquiv u,by simpa using h⟩

def stdJacobian (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (m : ℕ) : Query R (Fin p) :=
  .all r (.imp (.atom (.neg (matrixAll one fun i : Fin r => .zero (.var (.inl i)))))
    (.imp ((coneQuery one g).recode Formula.coeff
      (Sum.elim (fun i => .var (.inr i)) (fun i => .var (.inl i.2))))
      (jacChoices one fun rows : Fin m → Fin t =>
        jacChoices one fun cols : Fin m → Fin r =>
          .atom (.neg (.zero (jacMinor one g rows cols))))))

set_option maxHeartbeats 1500000 in
theorem stdJacobian_spec (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (m : ℕ) (x : Fin p → Ω) :
    holds c (stdJacobian one g m) x ↔ ∀ u : Fin r → Ω, u ≠ 0 →
      holds c (coneQuery one g) (Sum.elim x (fun j => u j.2)) →
      ∃ (rows : Fin m → Fin t) (cols : Fin m → Fin r),
        (Matrix.of fun i j => aeval (fun z : Fin 1 × Fin r => u z.2)
          (pderiv (0,cols j) ((g (rows i)).poly (familyCoeff c x)))).det ≠ 0 := by
  rw [stdJacobian,holds]
  apply forall_congr'
  intro u
  rw [holds,holds,Test.holds,matrixAll_spec,holds]
  apply imp_congr
  · simp [Test.holds,Formula.poly,funext_iff]
  rw [Query.recode_spec c c _ _ _ (by intro b; simp [Formula.poly])]
  have e : (fun i : Fin p ⊕ Fin 1 × Fin r => aeval (Sum.elim u x)
      (((Sum.elim (fun j => Formula.var (Sum.inr j))
        (fun j : Fin 1 × Fin r => Formula.var (Sum.inl j.2))) i).poly c)) =
      Sum.elim x (fun j : Fin 1 × Fin r => u j.2) := by
    funext i
    cases i <;> simp [Formula.poly]
  rw [e]
  apply imp_congr Iff.rfl
  simp only [jacChoices_spec,holds,Test.holds,jacMinor_eval c one hc,ne_eq]

end Q473Plus.Effect.Atlas.Query

