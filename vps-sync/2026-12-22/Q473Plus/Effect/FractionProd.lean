import Q473Plus.Effect.FractionArithmetic

namespace Q473Plus.Effect.Payload.FractionPair
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n m : ℕ}

def prodCode (f : Fin m → FractionPair K n) : FractionPair K n :=
  (List.ofFn f).foldr mul (coeff 1)

theorem prodCode_rep {v : Fin n → S} {f : Fin m → FractionPair K n} {g : Fin m → S}
    (h : ∀ i, representsFraction v (f i) (g i)) :
    representsFraction v (prodCode f) (∏ i, g i) := by
  induction m with
  | zero => simpa [prodCode] using coeff_rep v (1 : K)
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [prodCode, List.ofFn_succ, List.foldr_cons]
    exact mul_rep (h 0) (ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ))

end Q473Plus.Effect.Payload.FractionPair
