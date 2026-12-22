import Q473Plus.Effect.ConeReindex
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {q p r l : ℕ}

theorem ambient_reindex (c : R → k) (one : R) (j : Fin q → Fin p)
    (a : Fin l → Formula (R ⊕ Fin q) (Fin 1 × Fin r)) (x : Fin p → Ω) :
    let A := fun i => (a i).recode Formula.coeff (fun z => .var z.2)
    let B := fun i => ((a i).recode (Formula.coeff ∘ Sum.map id j) Formula.var).recode
      Formula.coeff (fun z => .var z.2)
    (∀ i, (B i).poly (familyCoeff c x) = (A i).poly (familyCoeff c (x ∘ j))) ∧
    (∀ z, equations (familyCoeff c x) (normalizedEquations (.inl one) B z) =
      equations (familyCoeff c (x ∘ j)) (normalizedEquations (.inl one) A z)) := by
  intro A B
  have he (v : R ⊕ Fin q) : familyCoeff c x (Sum.map id j v) =
      familyCoeff c (x ∘ j) v := by cases v <;> rfl
  have h (i) : (B i).poly (familyCoeff c x) = (A i).poly (familyCoeff c (x ∘ j)) := by
    dsimp only [A,B]
    induction a i <;> simp_all only [Formula.recode,Formula.poly,Function.comp_apply]
  refine ⟨h,fun z => ?_⟩
  unfold equations
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simpa only [normalizedEquations,Fin.cons_succ] using h i
end Q473Plus.Effect.Atlas.Query

