import SearchRootUHigh
import SearchRootUSub
import SearchRootDivision
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial Degree
variable {ι K : Type} [Field K]

def residueU (mul : ℕ → ℕ → ℕ) (one neg d : ℕ) (s : EquationCode ι) :
    UCode (Fin d ⊕ ι × Fin d) :=
  let p := substU mul one d s
  divideU mul neg d (monicU ι d one) (highU p) p

theorem evalResidueU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (h1 : c one = 1) (hn : c neg = -1)
    (s : EquationCode ι) :
    evalU c (residueU mul one neg d s) = universalResidue d (decodeEquation c s) := by
  have hq : (evalU c (monicU ι d one)).Monic := by
    rw [evalMonicU c one h1]
    exact universalMonic_monic
  have hd : (evalU c (monicU ι d one)).natDegree = d := by
    rw [evalMonicU c one h1, universalMonic, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact degree_sum_fin_lt _
  unfold residueU
  dsimp only
  rw [evalDivideU c mul neg d hm hn _ hq hd _ _ (evalU_degree_lt c _),
    evalMonicU c one h1, evalSubstU c mul one d hm h1]
  rfl

def equationsU (mul : ℕ → ℕ → ℕ) (one neg d : ℕ) (E : List (EquationCode ι)) :=
  E.flatMap fun s => (List.finRange d).map fun i =>
    coeffU (residueU mul one neg d s) i.val

theorem decodeEquationsU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (h1 : c one = 1) (hn : c neg = -1)
    (E : List (EquationCode ι)) :
    (equationsU mul one neg d E).map (decodeEquation c) =
      rootEquations (E.map (decodeEquation c)) d := by
  induction E with
  | nil => rfl
  | cons s E ih =>
    unfold equationsU rootEquations at *
    simp only [List.flatMap_cons,List.map_append,List.map_cons,ih,List.map_map,
      Function.comp_def,decodeCoeffU,evalResidueU c mul one neg d hm h1 hn]

#print axioms decodeEquationsU
end Q473Plus.Effect.FiniteProof.Extend19
