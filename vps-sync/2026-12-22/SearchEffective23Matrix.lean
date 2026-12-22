import SearchEffective23LengthUse
import Q473Plus.Effect.ExecuteAtlas

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas SearchEffective23Min
variable {L : Type} [Field L] [DecidableEq L] [Encodable L] [NumberField L]
    {q : ℕ} (P : Fin q → List (Formula L (Fin q))) (dim : ℕ)
    (ok : ∀ i : ↥(liveIndices P), ValidJacobianInput (P i.val))

noncomputable def liveMatrix (j : Fin (liveIndices P).card) : List ℕ :=
  let i := (liveIndices P).orderIsoOfFin rfl j
  ((codedSheet dim (P i.val) (ok i)).rows.toList.map Fin.val)

noncomputable def liveMatrixCode : ℕ :=
  Encodable.encode (List.ofFn (liveMatrix P dim ok))

theorem liveMatrix_length :
    (encodedLengths (liveMatrixCode P dim ok)).length = (liveIndices P).card := by
  simp [liveMatrixCode]

theorem liveMatrix_row (j : Fin (liveIndices P).card) :
    (encodedLengths (liveMatrixCode P dim ok)).getD j.val 0 =
      (codedSheet dim (P ((liveIndices P).orderIsoOfFin rfl j).val)
        (ok ((liveIndices P).orderIsoOfFin rfl j))).rows.card := by
  have hj := j.isLt
  simp [liveMatrixCode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
    hj, liveMatrix]

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
