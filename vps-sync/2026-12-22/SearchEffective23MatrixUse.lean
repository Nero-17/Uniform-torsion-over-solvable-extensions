import SearchEffective23Matrix

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas SearchEffective23Min

private theorem matrixResult {I : Type} {n : ℕ} (x t : ℕ)
    (length : (encodedLengths x).length = n)
    (d : Fin n ≃ I) (r : I → ℕ)
    (rows : ∀ j : Fin n, (encodedLengths x).getD j.val 0 = r (d j))
    (h : Nonempty (Σ i, Fin (r i))) (ht : t ∈ first (patchTest encodedSizes) x) :
    (Encodable.decode t).map (patchEquiv d r) = some (firstPatch d r h) := by
  subst n
  exact encodedSearchResult x t d r rows h ht

variable {L : Type} [Field L] [DecidableEq L] [Encodable L] [NumberField L]
    {q : ℕ} (P : Fin q → List (Formula L (Fin q))) (dim : ℕ)
    (ok : ∀ i : ↥(liveIndices P), ValidJacobianInput (P i.val))

theorem liveMatrix_result (t : ℕ)
    (ht : t ∈ first (patchTest encodedSizes) (liveMatrixCode P dim ok)) :
    let d := ((liveIndices P).orderIsoOfFin rfl).toEquiv
    let r := fun i : ↥(liveIndices P) => (codedSheet dim (P i.val) (ok i)).rows.card
    ∀ h : Nonempty (Σ i, Fin (r i)),
      (Encodable.decode t).map (patchEquiv d r) = some (firstPatch d r h) := by
  intro d r h
  exact matrixResult _ t (liveMatrix_length P dim ok) d r (liveMatrix_row P dim ok) h ht

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
