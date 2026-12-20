import SearchProject21BoundGeo
import SearchProject21Source
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {β ι K : Type} [Field K] {n : ℕ}

def baseClosed (e : (β ⊕ ι) ≃ Fin n) (s t : Query K (Fin n)) (q : ∀ i, Query K (PrefixSlots β ι i)) : Query K Empty :=
  rowCheck (.both s (rowNeg 1 (rename (Sum.elim (fun b => e (.inl b)) (fun v : Fin 0 × ι => Fin.elim0 v.1)) (q 0)))) t

theorem baseClosed_small (e : (β ⊕ ι) ≃ Fin n) (s t : Query K (Fin n)) (q : ∀ i, Query K (PrefixSlots β ι i)) (b : β → K) (p : ℕ → ι → K) (m : ℕ)
    (source : ∀ j < m, holds id s (flatRow e (Sum.elim b (p j))))
    (hc : holds id (baseClosed e s t q) (Empty.elim : Empty → AlgebraicClosure K))
    (ho : ¬ orderedOpen b p q []) : ∀ j < m, holds id t (flatRow e (Sum.elim b (p j))) := by
  intro j hj
  unfold baseClosed at hc
  apply (rowCheck_spec _ _).mp hc _
  rw [holds, rowNeg_spec id (1 : K) rfl, holds_rename]
  refine ⟨source j hj, ?_⟩
  have h : flatRow e (Sum.elim b (p j)) ∘ (Sum.elim (fun z => e (.inl z)) (fun v : Fin 0 × ι => Fin.elim0 v.1)) = algebraMap K (AlgebraicClosure K) ∘ orderedBase [] b p := by
    funext i
    cases i with
    | inl z => simp [flatRow, orderedBase]
    | inr v => exact Fin.elim0 v.1
  rw [h]
  exact ho

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def boundRow (a : wideNode J D)
    (q : ∀ i, Query (F a.2.1)
      (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i))
    (i : ℕ) (u : ProjectedTable J a) {w : ℕ}
    (layout : RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin w)
    (pick : baseIndex u.key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1)) :
    Row (F a.2.1) where
  width := w
  prior := rename (fun t => layout (.inl t)) (q i)
  source := rowFormula (layerCoeff F cs f N a.2.1)
    (sourceSlots layout) a.2.2.1 a.2.2.2
  nextOpen := rename (insertHead layout) (q (i+1))
  child := u.query F cs f N (projectionSlots layout pick u.idx)

#print axioms baseClosed_small
end Q473Plus.Effect.FiniteProof.Project19
