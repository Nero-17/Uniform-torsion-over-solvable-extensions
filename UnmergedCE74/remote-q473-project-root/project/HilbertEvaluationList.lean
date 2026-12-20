import HilbertNormalTable
namespace Q473Plus.Effect.Payload.HilbertBoundedCode
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}

/-- A fixed finite collection of evaluation tables, shared by all cones.
A row records its pivot flag or an entry of the expansion in the selected
independent columns. The selector depends only on the evaluated cone. -/
structure EvaluationList (L I : Type) [Field L] (arity : I → Type) (n r : ℕ) where
  component : Fin n → I
  width : Fin n → ℕ
  eval : ∀ j, Fin (width j) → (arity (component j) → Fin r → L) → L
  source : ∀ j, Fin (width j)
  entry : ∀ j, Option (Fin (width j))
namespace EvaluationList

variable (E : EvaluationList L I arity n r)

def column (j : Fin n) (S : Set (arity (E.component j) → Fin r → L))
    (k : Fin (E.width j)) : S → L :=
  fun x => E.eval j k x.val

noncomputable def pivots (j : Fin n) (S : Set (arity (E.component j) → Fin r → L)) :
    Finset (Fin (E.width j)) := by
  classical
  exact Finset.univ.filter (fun i => E.column j S i ∉
    Submodule.span L (E.column j S '' Set.Iio i))

theorem pivot_iff (j : Fin n) (S : Set (arity (E.component j) → Fin r → L))
    (i : Fin (E.width j)) :
    i ∈ E.pivots j S ↔ E.column j S i ∉ Submodule.span L (E.column j S '' Set.Iio i) := by
  classical
  simp [pivots]

theorem same_pivots (j : Fin n) (S T : Set (arity (E.component j) → Fin r → L))
    (h : ∀ i, E.column j S i ∈ Submodule.span L (E.column j S '' Set.Iio i) ↔
      E.column j T i ∈ Submodule.span L (E.column j T '' Set.Iio i)) :
    E.pivots j S = E.pivots j T := by
  ext i
  rw [E.pivot_iff, E.pivot_iff, h]

#print axioms same_pivots
end EvaluationList
end Q473Plus.Effect.Payload.HilbertBoundedCode
