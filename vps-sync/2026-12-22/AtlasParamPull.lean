import CommonSpecialize

namespace Q473Plus.Effect.Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n c d : ℕ}

theorem specializeGraphParameter_relabel (f : Fin c → Fin d) (y : Fin d → L)
    (p : Formula K (Fin n ⊕ Fin c)) :
    specializeGraphParameter y (p.relabel (Sum.map id f)) =
      specializeGraphParameter (y ∘ f) p := by
  induction p with
  | var i => cases i <;> rfl
  | coeff _ => rfl
  | _ => simp_all only [Formula.relabel, specializeGraphParameter]

theorem specializeGraphParameter_relabel_list (f : Fin c → Fin d) (y : Fin d → L)
    (ps : List (Formula K (Fin n ⊕ Fin c))) :
    (ps.map (fun p => p.relabel (Sum.map id f))).map (specializeGraphParameter y) =
      ps.map (specializeGraphParameter (y ∘ f)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, specializeGraphParameter_relabel, ih]

#print axioms specializeGraphParameter_relabel_list
end Q473Plus.Effect.Atlas.Query
