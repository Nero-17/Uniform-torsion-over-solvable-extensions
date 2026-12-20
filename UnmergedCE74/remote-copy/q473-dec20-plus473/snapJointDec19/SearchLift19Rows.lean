import SearchLift19Coords
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19

theorem realizeRows {α B X C Y K Ω : Type} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
    [Encodable (X → K)] {n r s : ℕ} (e : ℕ ≃ (Fin n → K))
    (occ : α → ℕ → Prop) (a b : α) (d : ℕ)
    (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
    (p' q' : List (EquationCode (C ⊕ Y)))
    (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
    (charts : (B → K) → (X → K) →
      List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)))
    (base : C ≃ B ⊕ Fin n) (point : Y ≃ X)
    (i : B ⊕ X ≃ Fin r) (j : Fin s ≃ B)
    (l : Query K (Fin n ⊕ Fin s)) (g : Query K (Fin n ⊕ Fin r))
    (graph : ∀ u x (y : Fin n → Ω), holds id g (Sum.elim y (sourceInput i u x)) ↔
      chartGraph (charts u x) y)
    (ok : ∀ k ∈ liftTests d (rowsAt c p q i) l (fun t => i (.inl (j t))) g
      (rowsAt c' p' q' (targetIndex i base point)), holds id k (Empty.elim : Empty → Ω)) :
    Branches19Tables occ a d b := by
  refine realizeTables e occ a b d c c' p q p' q' src dst charts base point
    (rowsAt c p q i) l (fun t => i (.inl (j t))) g (rowsAt c' p' q' (targetIndex i base point))
    (sourceInput i) (fun u => algebraMap K Ω ∘ u ∘ j) (sourceInput_project i j)
    ?_ graph ?_ ok
  · intro u x h
    exact (rowsAt_spec c p q i _ _ (sourceInput_eq i u x)).mpr h
  · intro u x z h
    exact (rowsAt_spec c' p' q' _ _ _ (targetIndex_eq i base point u x z)).mp h

#print axioms realizeRows
end Q473Plus.Effect.FiniteProof.Lift19
