import SearchProject21BoundGeo
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

noncomputable def orderedCoord {β ι K : Type} [Field K] {n w : ℕ}
    (b : β → K) (p : ℕ → ι → K) (e : PrefixSlots β ι n ≃ Fin w)
    (xs : List ℕ) : Fin w → AlgebraicClosure K :=
  if h : xs.length = n then
    flatRow (h.symm ▸ e : PrefixSlots β ι xs.length ≃ Fin w) (orderedBase xs b p)
  else fun _ => 0

theorem orderedTop {β ι K : Type} [Field K] {n : ℕ}
    (b : β → K) (p : ℕ → ι → K)
    (q : ∀ i, Query K (PrefixSlots β ι i))
    (d : Diagram K) (e : PrefixSlots β ι n ≃ Fin d.p)
    (dom : d.dom = rename e (q n))
    (xs : List ℕ) (hl : xs.length = n) (ho : orderedOpen b p q xs) :
    holds id d.dom (orderedCoord b p e xs) := by
  subst n
  rw [dom, holds_rename, orderedCoord, dif_pos rfl]
  change holds id (q xs.length) (flatRow e (orderedBase xs b p) ∘ e)
  rw [flatRow_comp]
  exact ho

#print axioms orderedTop
end Q473Plus.Effect.FiniteProof.Project19
