import SearchEffective23Matrix

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas LineProjector SearchEffective23Min
variable {L : Type} [Field L] [DecidableEq L] [Encodable L] [NumberField L]
    {q : ℕ} (P : Fin q → List (Formula L (Fin q))) (dim : ℕ)
    (ok : ∀ i : ↥(liveIndices P), ValidJacobianInput (P i.val))
    {R : Type} [CommRing R] [IsDomain R] [Algebra L R] [DecidableEq R] [Algebra.Smooth L R]

theorem liveMatrix_jacobian (j : Fin (liveIndices P).card) (x : Fin q → R)
    (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (P ((liveIndices P).orderIsoOfFin rfl j).val)) :
    let rows := surviving (minorProjector (jacobianSearch x full
      (P ((liveIndices P).orderIsoOfFin rfl j).val) rel).val (subsetRows q dim))
    liveMatrix P dim ok j = rows.toList.map Fin.val ∧
    (encodedLengths (liveMatrixCode P dim ok)).getD j.val 0 = rows.card := by
  let i := (liveIndices P).orderIsoOfFin rfl j
  have hr : (codedSheet dim (P i.val) (ok i)).rows =
      surviving (minorProjector (jacobianSearch x full (P i.val) rel).val (subsetRows q dim)) :=
    ChartSheet.rows_eq x full (P i.val) rel dim
  exact ⟨congrArg (fun s => s.toList.map Fin.val) hr,
    (liveMatrix_row P dim ok j).trans (congrArg Finset.card hr)⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
