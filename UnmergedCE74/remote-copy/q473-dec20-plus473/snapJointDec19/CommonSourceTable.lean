import CommonSourceIso
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ}

def sourceTensorWord (f : Formula K (Fin (n+d))) : Formula K (Fin (n+1) ⊕ Fin d) :=
  f.recode Formula.coeff (Fin.append (fun i : Fin n => Formula.var (.inl i.succ))
    (fun i : Fin d => Formula.var (.inr i)))

def sourceBaseWord (p : Formula K (Fin n)) : Formula K (Fin (n+1) ⊕ Fin d) :=
  p.recode Formula.coeff (fun i => Formula.var (.inl i.succ))

def sourceParamTable (E : List (Formula K (Fin n))) (f : Formula K (Fin (n+d))) :
    List (Formula K (Fin (n+1) ⊕ Fin d)) :=
  .sub (.mul (sourceTensorWord f) (.var (.inl 0))) (.coeff 1) :: E.map sourceBaseWord

theorem sourceTensorWord_spec (y : Fin d → L) (f : Formula K (Fin (n+d))) :
    specializeGraphParameter y (sourceTensorWord f) = shiftFormula (tensorFormula y f) := by
  unfold sourceTensorWord tensorFormula
  induction f with
  | var i =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Formula.recode,Fin.append_left,specializeGraphParameter,shiftFormula]
    · simp [Formula.recode,Fin.append_right,specializeGraphParameter,shiftFormula]
  | _ => simp_all [Formula.recode,specializeGraphParameter,shiftFormula]

theorem sourceBaseWord_spec (y : Fin d → L) (p : Formula K (Fin n)) :
    specializeGraphParameter y (sourceBaseWord p) =
      shiftFormula (p.recode (Formula.coeff ∘ algebraMap K L) Formula.var) := by
  unfold sourceBaseWord
  induction p <;> simp_all [Formula.recode,specializeGraphParameter,shiftFormula]

theorem sourceParamTable_spec (y : Fin d → L) (E : List (Formula K (Fin n)))
    (f : Formula K (Fin (n+d))) :
    (sourceParamTable E f).map (specializeGraphParameter y) =
      refineEquations (baseEquations L E) (tensorFormula y f) := by
  simp only [sourceParamTable, List.map_cons, specializeGraphParameter, sourceTensorWord_spec,
    map_one, refineEquations, baseEquations, List.map_map]
  congr 1
  exact List.map_congr_left (fun p _ => sourceBaseWord_spec y p)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
