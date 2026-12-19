import Q473Plus.Effect.OrbitQuery

namespace Q473Plus.Effect.Atlas.Query

variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def equal (one : R) : {n : ℕ} → (Fin n → I) → (Fin n → I) → Query R I
  | 0, _, _ => .atom (.zero (.sub (.coeff one) (.coeff one)))
  | _n+1, i, j => .both (.atom (.zero (.sub (.var (i 0)) (.var (j 0)))))
      (equal one (i ∘ Fin.succ) (j ∘ Fin.succ))

theorem holds_equal {n : ℕ} (c : R → k) (one : R) (i j : Fin n → I) (x : I → Ω) :
    holds c (equal one i j) x ↔ x ∘ i = x ∘ j := by
  induction n with
  | zero => simp [equal, holds, Test.holds, Formula.poly, funext_iff]
  | succ n ih =>
    rw [equal, holds, ih]
    simp only [holds, Test.holds, Formula.poly, map_sub, MvPolynomial.aeval_X, sub_eq_zero]
    constructor
    · rintro ⟨h, e⟩
      funext a
      exact Fin.cases h (fun b => congrFun e b) a
    · intro h
      exact ⟨congrFun h 0, funext fun b => congrFun h b.succ⟩

end Q473Plus.Effect.Atlas.Query
