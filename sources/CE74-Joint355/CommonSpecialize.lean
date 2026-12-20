import CommonTransfer
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] {c m n : ℕ}

def specializeGraphParameter (a : Fin c → L) : Formula K (Fin m ⊕ Fin c) → Formula L (Fin m)
  | .coeff t => .coeff (algebraMap K L t)
  | .var (.inl i) => .var i
  | .var (.inr i) => .coeff (a i)
  | .add p q => .add (specializeGraphParameter a p) (specializeGraphParameter a q)
  | .mul p q => .mul (specializeGraphParameter a p) (specializeGraphParameter a q)
  | .sub p q => .sub (specializeGraphParameter a p) (specializeGraphParameter a q)

theorem eval_specializeGraphParameter (a : Fin c → L) (x : Fin m → Ω) (p : Formula K (Fin m ⊕ Fin c)) :
    aeval (Sum.elim x (algebraMap L Ω ∘ a)) (p.poly id) =
      chartExpression x (specializeGraphParameter a p) := by
  induction p with
  | var i => cases i <;> simp [Formula.poly, specializeGraphParameter, chartExpression]
  | coeff t => simp [Formula.poly, specializeGraphParameter, chartExpression, IsScalarTower.algebraMap_apply K L Ω]
  | _ => simp_all [Formula.poly, specializeGraphParameter, chartExpression]

def vanishes {I : Type} : List (Formula K I) → Query K I
  | [] => .atom (.zero (.coeff 0))
  | p :: ps => .both (.atom (.zero p)) (vanishes ps)

theorem vanishes_spec (a : Fin c → L) (x : Fin m → Ω) (ps : List (Formula K (Fin m ⊕ Fin c))) :
    holds id (vanishes ps) (Sum.elim x (algebraMap L Ω ∘ a)) ↔
      ∀ p ∈ ps.map (specializeGraphParameter a), chartExpression x p = 0 := by
  induction ps <;> simp_all [vanishes, holds, Test.holds, Formula.poly, eval_specializeGraphParameter]

def graphEqs (g : Fin n → Formula K (Fin m ⊕ Fin c)) : Query K (Fin m ⊕ Fin n ⊕ Fin c) :=
  vanishes (List.ofFn (fun i => Formula.sub ((g i).relabel (Sum.map id Sum.inr))
    (.var (.inr (.inl i)))))

theorem graphEqs_spec (a : Fin c → L) (x : Fin m → Ω) (y : Fin n → Ω)
    (g : Fin n → Formula K (Fin m ⊕ Fin c)) :
    holds id (graphEqs g) (Sum.elim x (Sum.elim y (algebraMap L Ω ∘ a))) ↔
      ∀ i, chartExpression x (specializeGraphParameter a (g i)) = y i := by
  have eq : (Sum.elim x (Sum.elim y (algebraMap L Ω ∘ a))) ∘ Sum.map id Sum.inr =
      Sum.elim x (algebraMap L Ω ∘ a) := by funext i; cases i <;> rfl
  have aux {I : Type} (ps : List (Formula K I)) (z : I → Ω) :
      holds id (vanishes ps) z ↔ ∀ p ∈ ps, aeval z (p.poly id) = 0 := by
    induction ps <;> simp_all [vanishes, holds, Test.holds, Formula.poly]
  simp [graphEqs,aux,List.mem_ofFn,Formula.poly,Formula.eval_relabel,eq,eval_specializeGraphParameter,sub_eq_zero]
#print axioms graphEqs_spec
end Q473Plus.Effect.Atlas.Query
