import Q473Plus.Effect.ExceptionalSeed
import Q473Plus.Effect.PacketReturn
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def coeffExpr (a : Formula K I) : Coeff → Formula K I
  | [] => .coeff 0
  | r :: rs => .add (.coeff ((r.1 : K) / r.2)) (.mul a (coeffExpr a rs))

def wordExpr (X : List (Formula K I)) : List ℕ → Formula K I
  | [] => .coeff 1
  | i :: is => .mul (X[i]?.getD (.coeff 0)) (wordExpr X is)

def cutExpr (a : Formula K I) (X : List (Formula K I)) : Poly → Formula K I
  | [] => .coeff 0
  | z :: zs => .add (.mul (coeffExpr a z.2) (wordExpr X z.1)) (cutExpr a X zs)

variable (a : Formula K I) (X : List (Formula K I)) (y : I → Ω)

theorem coeffExpr_eval (p : Coeff) :
    aeval y ((coeffExpr a p).poly id) = value (aeval y (a.poly id)) p := by
  induction p with
  | nil => simp [coeffExpr,Formula.poly,value]
  | cons r rs ih =>
    unfold value at *
    simp [coeffExpr,Formula.poly,ih]

theorem wordExpr_eval (w : List ℕ) :
    aeval y ((wordExpr X w).poly id) =
      (w.map (fun i => (X.map fun t => aeval y (t.poly id))[i]?.getD 0)).prod := by
  induction w with
  | nil => simp [wordExpr,Formula.poly]
  | cons i is ih =>
    simp only [wordExpr,Formula.poly,map_mul,ih,List.map_cons,List.getElem?_map,List.prod_cons]
    cases X[i]? <;> simp [Formula.poly]

theorem cutExpr_eval (p : Poly) :
    aeval y ((cutExpr a X p).poly id) =
      Payload.eval (aeval y (a.poly id)) (X.map fun t => aeval y (t.poly id)) p := by
  induction p with
  | nil => simp [cutExpr,Formula.poly,Payload.eval]
  | cons z zs ih =>
    unfold Payload.eval at *
    simp only [cutExpr,Formula.poly,map_add,map_mul,ih,wordExpr_eval,coeffExpr_eval,
      List.map_cons,List.sum_cons]

def rawCutQuery (out : Cut) : Query K I :=
  .atom (.zero (cutExpr a X out.2))

theorem rawCutQuery_spec (out : Cut) :
    Atlas.Query.holds id (rawCutQuery a X out) y ↔
      Payload.eval (aeval y (a.poly id)) (X.map fun t => aeval y (t.poly id)) out.2 = 0 := by
  change aeval y ((cutExpr a X out.2).poly id) = 0 ↔ _
  rw [cutExpr_eval]
end Q473Plus.Effect.Payload
