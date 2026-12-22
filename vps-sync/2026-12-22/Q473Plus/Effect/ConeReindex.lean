import Q473Plus.Effect.ConeQuery
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω J : Type} [Field k] [Field Ω] [Algebra k Ω] {q p l : ℕ}

theorem coneIdeal_reindex (c : R → k) (j : Fin q → Fin p)
    (a : Fin l → Formula (R ⊕ Fin q) J) (x : Fin p → Ω) :
    coneIdeal c (fun i => (a i).recode (Formula.coeff ∘ Sum.map id j) Formula.var) x =
      coneIdeal c a (x ∘ j) := by
  have eq (P : Formula (R ⊕ Fin q) J) :
      (P.recode (Formula.coeff ∘ Sum.map id j) Formula.var).poly (familyCoeff c x) =
        P.poly (familyCoeff c (x ∘ j)) := by
    have he (v : R ⊕ Fin q) : familyCoeff c x (Sum.map id j v) =
        familyCoeff c (x ∘ j) v := by cases v <;> rfl
    induction P <;> simp_all only [Formula.recode,Formula.poly,Function.comp_apply]
  unfold coneIdeal
  simp only [eq]
end Q473Plus.Effect.Atlas.Query

