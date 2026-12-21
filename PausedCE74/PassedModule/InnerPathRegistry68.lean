import CheckedProjection66

namespace Q473Plus.Effect.FiniteProof
open Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {α : Type} [DecidableEq α]

def projectionLookup68 (rows : List (α × α × List α)) (a : α) (t : ℕ) :
    Option (α × List α) :=
  (rows[t]?).bind fun row => if row.1 = a then some row.2 else none

theorem projectionLookup68_iff (rows : List (α × α × List α)) (a : α) (t : ℕ)
    (b : α) (fs : List α) :
    projectionLookup68 rows a t = some (b,fs) ↔ rows[t]? = some (a,b,fs) := by
  unfold projectionLookup68
  cases h : rows[t]? with
  | none => simp
  | some row =>
    obtain ⟨src,c,gs⟩ := row
    by_cases eq : src = a
    · subst src
      simp
    · simp [eq]

theorem projectionLookup68_mem (rows : List (α × α × List α)) (a b : α) (fs : List α) :
    (∃ t, projectionLookup68 rows a t = some (b,fs)) ↔ (a,b,fs) ∈ rows := by
  constructor
  · rintro ⟨t,h⟩
    have hr := (projectionLookup68_iff rows a t b fs).mp h
    by_cases ht : t < rows.length
    · rw [List.getElem?_eq_getElem ht] at hr
      exact List.mem_iff_get.mpr ⟨⟨t,ht⟩,Option.some.inj hr⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt ht)] at hr
      contradiction
  · intro hm
    obtain ⟨j,he⟩ := List.mem_iff_get.mp hm
    refine ⟨j.val,(projectionLookup68_iff rows a j.val b fs).mpr ?_⟩
    rw [List.getElem?_eq_getElem j.isLt]
    exact congrArg some he

theorem projectionLookup68_append (rows extra : List (α × α × List α)) (a : α) (t : ℕ)
    (ht : t < rows.length) :
    projectionLookup68 (rows ++ extra) a t = projectionLookup68 rows a t := by
  unfold projectionLookup68
  rw [List.getElem?_append_left ht]

end

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def ProjectionRow68 (a b : wideNode J D) (fs : List (wideNode J D)) : Prop :=
  CheckedProjection66 fs.length (Strat23Support.tableFamily J F cs f N b).occurs
    (fun j => (Strat23Support.tableFamily J F cs f N (fs[j]?.getD b)).occurs)
    (Strat23Support.tableFamily J F cs f N a)

theorem projectionTables68 [DecidableEq (wideNode J D)]
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (valid : ∀ a b fs, (a,b,fs) ∈ rows → ProjectionRow68 J F cs f N a b fs)
    (a : wideNode J D) (t : ℕ) (b : wideNode J D) (fs : List (wideNode J D))
    (hit : projectionLookup68 rows a t = some (b,fs)) :
    CheckedProjection66 fs.length (Strat23Support.tableFamily J F cs f N b).occurs
      (fun j => (Strat23Support.tableFamily J F cs f N (fs[j]?.getD b)).occurs)
      (Strat23Support.tableFamily J F cs f N a) :=
  valid a b fs ((projectionLookup68_mem rows a b fs).mp ⟨t,hit⟩)

#print axioms projectionTables68
end Q473Plus.Effect.FiniteProof
