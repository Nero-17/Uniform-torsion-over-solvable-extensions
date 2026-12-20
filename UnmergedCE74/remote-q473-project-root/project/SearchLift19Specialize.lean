import SearchLift19Rows
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Leaf19
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n r : ℕ}

noncomputable def specializeLift (v : Fin r → K) :
    MvPolynomial (Fin n ⊕ Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ v))

theorem eval_specializeLift (v : Fin r → K) (y : Fin n → Ω)
    (p : MvPolynomial (Fin n ⊕ Fin r) K) :
    MvPolynomial.aeval y (specializeLift v p) =
      MvPolynomial.aeval (Sum.elim y (algebraMap K Ω ∘ v)) p := by
  have h : (MvPolynomial.aeval y).comp (specializeLift v) =
      MvPolynomial.aeval (Sum.elim y (algebraMap K Ω ∘ v)) := by
    ext i
    cases i <;> simp [specializeLift]
  exact DFunLike.congr_fun h p

noncomputable def chartRows (c : ℕ → K) (p q : List (EquationCode (Fin n ⊕ Fin r)))
    (v : Fin r → K) : List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)) :=
  [((p.map (decodeEquation c)).map (specializeLift v),
    (q.map (decodeEquation c)).map (specializeLift v))]

theorem rows_graph (c : ℕ → K) (p q : List (EquationCode (Fin n ⊕ Fin r)))
    (v : Fin r → K) (y : Fin n → Ω) :
    holds id (rowsAt c p q id) (Sum.elim y (algebraMap K Ω ∘ v)) ↔
      chartGraph (chartRows c p q v) y := by
  rw [rowsAt,holds_rename,Function.comp_id,holds,
    equations_spec (0 : K) 1 c id rfl rfl,opensList_spec]
  simp [chartGraph,chartRows,eval_specializeLift]

#print axioms rows_graph
end Q473Plus.Effect.FiniteProof.Lift19
