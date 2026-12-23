import s04_979_2_conditional
import Mathlib.Logic.Encodable.Pi

namespace Q473Plus.Effect.Search979.Witness
variable (K : Type)

/-- Each term carries its whole exponent vector and the coefficients of
1,z,...,z^(d-1) in the common extension presentation. -/
abbrev Sparse (d varCount : ℕ) :=
  List ((Fin varCount → ℕ) × (Fin d → K))

abbrev FractionData (d varCount : ℕ) :=
  Sparse K d varCount × Sparse K d varCount

/-- A chart records its opening polynomial and a list of differential
multi-indices with rational coefficient expressions. -/
abbrev Chart (d varCount : ℕ) :=
  Sparse K d varCount × List (List (Fin varCount) × FractionData K d varCount)

abbrev Overlap (d varCount charts : ℕ) :=
  Fin charts × Fin charts × Sparse K d varCount ×
    List (FractionData K d varCount × FractionData K d varCount)

/-- The first two natural fields represent n-1 and a-1. The next four
encode the extension degree minus one, source variable count, projective
ambient dimension and number of charts. The extension polynomial has
implicit leading coefficient one. -/
abbrev Presentation :=
  Σ nPred : ℕ, Σ aPred : ℕ, Σ dPred : ℕ, Σ s : ℕ, Σ r : ℕ, Σ c : ℕ,
    (Fin (dPred + 1) → K) ×
    List (Sparse K (dPred + 1) (r + 1)) ×
    (Fin (r + 1) → FractionData K (dPred + 1) s) ×
    (Fin c → Chart K (dPred + 1) (r + 1)) ×
    List (Overlap K (dPred + 1) (r + 1) c)

variable [Encodable K]
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000

/-- The only alphabet symbol is a tally mark. The dependent sigma and
finite function encoders operate directly on the displayed lists. -/
def encode (x : Presentation K) : List Unit :=
  List.replicate (Encodable.encode x) ()

def decode (w : List Unit) : Option (Presentation K) :=
  Encodable.decode w.length

theorem recover (x : Presentation K) : decode K (encode K x) = some x := by
  unfold decode encode
  rw [List.length_replicate, Encodable.encodek]

theorem simultaneous (x : Presentation K)
    (stops : List Unit → ℕ → Prop) (total : ∀ u, ∃ t, stops u t) :
    x ∈ (round [()] (encode K x).length).filterMap (decode K) ∧
    ∃ T : ℕ, ∀ u ∈ round [()] (encode K x).length, ∃ t ≤ T, stops u t := by
  exact complete_round [()] (fun a => by cases a; simp) (decode K)
    stops total (encode K x) x (recover K x)

end Q473Plus.Effect.Search979.Witness
