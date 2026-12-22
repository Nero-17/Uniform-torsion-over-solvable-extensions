import Q473Plus.Effect.PadCoordinates
import Q473Plus.Effect.ChartTuple
import Q473Plus.Effect.FractionArithmetic

namespace Q473Plus.Effect.Payload
open Atlas

variable {K S J : Type} [Field K] [Field S] [Algebra K S] {n l d : ℕ}
    (X : Fin l → FractionPair K n) (hCode : J → FractionPair K n)

def localHCode (j : J) (i : Fin l) : FractionPair K n :=
  FractionPair.mul (X i) (hCode j)

def padCode (j : J) (lookup : Fin d → Option (Fin l)) (a : Fin d) : FractionPair K n :=
  (lookup a).elim (FractionPair.coeff 0) (localHCode X hCode j)

variable (v : Fin n → S) (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (mem : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (hx : ∀ i, representsFraction v (X i) (H i).1)
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))

include mem hx hh in
theorem localHCode_correct (j : J) (i : Fin l) :
    representsFraction v (localHCode X hCode j i) ((H i).2 j : S) := by
  have e : ((H i).2 j : S) = (H i).1 * (h j : S) := by
    obtain ⟨s,hs⟩ := mem i
    rw [← hs]
    change s.val * chartFactor h t (1,0) j = s.val * (h j : S)
    simp [chartFactor]
  rw [e]
  exact FractionPair.mul_rep (hx i) (hh j)

include mem hx hh in
theorem padCode_correct (j : J) (lookup : Fin d → Option (Fin l)) (a : Fin d) :
    representsFraction v (padCode X hCode j lookup a)
      (padCoordinates (A j) lookup (fun i => (H i).2 j) a : S) := by
  unfold padCode padCoordinates
  cases lookup a with
  | none =>
    change representsFraction v (FractionPair.coeff (0 : K)) (0 : S)
    simpa only [map_zero] using FractionPair.coeff_rep v (0 : K)
  | some i => exact localHCode_correct X hCode v A h t H mem hx hh j i

end Q473Plus.Effect.Payload

