import CommonSourceTable
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m c d : ℕ}

def sourceRelabel (i : Fin c → Fin d) (f : Formula K (Fin (m+c))) :
    Formula K (Fin (m+d)) :=
  f.relabel (Fin.append (fun j : Fin m => Fin.castAdd d j)
    (fun j : Fin c => Fin.natAdd m (i j)))

theorem tensorFormula_sourceRelabel (i : Fin c → Fin d) (y : Fin d → L)
    (f : Formula K (Fin (m+c))) :
    tensorFormula y (sourceRelabel (m := m) i f) = tensorFormula (y ∘ i) f := by
  unfold sourceRelabel tensorFormula
  induction f with
  | var k =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [Formula.relabel, Formula.recode, Fin.append_left]
    · simp [Formula.relabel, Formula.recode, Fin.append_right]
  | _ => simp_all [Formula.relabel, Formula.recode]

theorem sourceParamTable_relabel (i : Fin c → Fin d) (y : Fin d → L)
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c))) :
    (sourceParamTable P (sourceRelabel (m := m) i f)).map (specializeGraphParameter y) =
      (sourceParamTable P f).map (specializeGraphParameter (y ∘ i)) := by
  rw [sourceParamTable_spec, sourceParamTable_spec, tensorFormula_sourceRelabel]

#print axioms sourceParamTable_relabel
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
