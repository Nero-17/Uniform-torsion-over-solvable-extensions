import Q473Plus.Effect.SegreFormula

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {t p n r : ℕ}

private def groupSegreVars (idx : Fin n ≃ TripleIndex r) :
    Fin p ⊕ Fin 1 × Fin n → Formula R (Fin r ⊕ Fin r ⊕ Fin r ⊕ Fin p) :=
  Sum.elim (fun i => .var (.inr (.inr (.inr i)))) (fun j =>
    .mul (.mul (.var (.inl (idx j.2).1)) (.var (.inr (.inl (idx j.2).2.1))))
      (.var (.inr (.inr (.inl (idx j.2).2.2)))))

def groupSegre (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n))
    (idx : Fin n ≃ TripleIndex r) : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ Fin p) :=
  (coneQuery one g).recode Formula.coeff (groupSegreVars idx)

theorem groupSegre_spec (c : R → k) (one : R)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (idx : Fin n ≃ TripleIndex r)
    (x : Fin p → Ω) (a b d : Fin r → Ω) :
    holds c (groupSegre one g idx) (Sum.elim a (Sum.elim b (Sum.elim d x))) ↔
      (fun j : Fin 1 × Fin n => segrePoint a b d (idx j.2)) ∈
        zeroLocus Ω (coneIdeal c g x) := by
  have e : (fun i : Fin p ⊕ Fin 1 × Fin n =>
      aeval (Sum.elim a (Sum.elim b (Sum.elim d x))) ((groupSegreVars idx i).poly c)) =
      Sum.elim x (fun j : Fin 1 × Fin n => segrePoint a b d (idx j.2)) := by
    funext i
    cases i <;> simp [groupSegreVars,Formula.poly,segrePoint]
  rw [groupSegre,Query.recode_spec c c _ _ _ (by intro i; simp [Formula.poly]),
    e,coneQuery_spec]

end Q473Plus.Effect.Atlas.Query

