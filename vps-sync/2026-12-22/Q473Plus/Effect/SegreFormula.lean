import Q473Plus.Effect.SegreGraph
import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p t n : ℕ}

def segreFormula (idx : Fin n ≃ TripleIndex r)
    (g : Formula (R ⊕ Fin p) (Fin 1 × Fin n)) :
    Formula (R ⊕ Fin p) (Fin 3 × Fin r) :=
  g.recode Formula.coeff fun j =>
    .mul (.mul (.var (0,(idx j.2).1)) (.var (1,(idx j.2).2.1))) (.var (2,(idx j.2).2.2))

theorem segreFormula_spec (c : R → k) (one : R) (idx : Fin n ≃ TripleIndex r)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (x : Fin p → Ω)
    (u : Fin 3 → Fin r → Ω) :
    holds c (coneQuery one (fun i => segreFormula idx (g i))) (Sum.elim x (Function.uncurry u)) ↔
    holds c (coneQuery one g) (Sum.elim x (fun j =>
      segrePoint (u 0) (u 1) (u 2) (idx j.2))) := by
  have test {J : Type} (a : Fin t → Formula (R ⊕ Fin p) J) (v : J → Ω) :
      holds c (coneQuery one a) (Sum.elim x v) ↔
        ∀ i, aeval v ((a i).poly (familyCoeff c x)) = 0 := by
    rw [coneQuery,holds,matrixAll_spec]
    apply forall_congr'
    intro i
    rw [Test.holds,Formula.recode_eval (familyCoeff c x) c _ _ _ (by
      intro b; cases b <;> simp [familyCoeff,Formula.poly])]
    simp [Formula.poly]
  rw [test,test]
  apply forall_congr'
  intro i
  rw [segreFormula,Formula.recode_eval (familyCoeff c x) (familyCoeff c x)
    Formula.coeff _ _ (by intro b; simp [Formula.poly])]
  simp [Formula.poly,Function.uncurry,segrePoint]

end Q473Plus.Effect.Atlas.Query

