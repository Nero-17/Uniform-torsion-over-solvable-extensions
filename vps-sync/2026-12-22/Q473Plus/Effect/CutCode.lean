import Q473Plus.Effect.FractionProd
import Q473Plus.Effect.FractionSum

namespace Q473Plus.Effect.Payload
open Atlas

variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

def cutCode {l d : ℕ} (X : Fin l → FractionPair K n) (C : (Fin d → Fin l) → K) :
    FractionPair K n :=
  FractionPair.sumCode fun w : Fin d → Fin l =>
    FractionPair.mul (FractionPair.coeff (C w)) (FractionPair.prodCode fun i => X (w i))

theorem cutCode_rep {l d : ℕ} {v : Fin n → S} {X : Fin l → FractionPair K n}
    {H : Fin l → S} (hx : ∀ i, representsFraction v (X i) (H i))
    (C : (Fin d → Fin l) → K) :
    representsFraction v (cutCode X C) (∑ w, C w • ∏ i, H (w i)) := by
  unfold cutCode
  apply FractionPair.sumCode_rep
  intro w
  rw [Algebra.smul_def]
  exact FractionPair.mul_rep (FractionPair.coeff_rep v (C w))
    (FractionPair.prodCode_rep (f := fun i => X (w i)) (g := fun i => H (w i))
      fun i => hx (w i))

end Q473Plus.Effect.Payload

