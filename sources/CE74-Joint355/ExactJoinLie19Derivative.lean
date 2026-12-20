import Q473Plus.Lie.GridOps

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas MvPolynomial

variable {σ : Type} [DecidableEq σ]

def formalPartial (j : σ) : Formula ℤ σ → Formula ℤ σ
  | .coeff _ => .coeff 0
  | .var i => .coeff (if i = j then 1 else 0)
  | .add a b => .add (formalPartial j a) (formalPartial j b)
  | .sub a b => .sub (formalPartial j a) (formalPartial j b)
  | .mul a b => .add (.mul a (formalPartial j b)) (.mul b (formalPartial j a))

theorem formalPartial_spec (j : σ) (a : Formula ℤ σ) :
    poly id (formalPartial j a) = pderiv j (poly id a) := by
  induction a with
  | coeff z => simp [formalPartial,poly]
  | var i =>
    by_cases h : i = j
    · subst i
      simp [formalPartial,poly]
    · simp [formalPartial,poly,h]
  | add a b ha hb => simp only [formalPartial,poly,ha,hb,map_add]
  | sub a b ha hb => simp only [formalPartial,poly,ha,hb,map_sub]
  | mul a b ha hb => simp [formalPartial,poly,ha,hb]

end Q473Plus.Lie.Grid

