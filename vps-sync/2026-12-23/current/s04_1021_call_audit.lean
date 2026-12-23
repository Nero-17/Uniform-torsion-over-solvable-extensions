import s04_1021_4_conditional

namespace Q473.CE74.R1021.CallAudit

variable {S I O Node : Type*} [DecidableEq S] [DecidableEq O] {n : ℕ}
variable (step : S → Option S) (init : I → S) (decode : S → Option O)
    (dom : I → Bool) (input : Node → Fin n → I)

def traceOK : S → List S → S → Bool
  | s, [], t => decide (s = t)
  | s, u :: us, t => decide (step s = some u) && traceOK u us t

theorem trace_spec (s : S) (xs : List S) (t : S) :
    traceOK step s xs t = true ↔ Valid step s xs t := by
  induction xs generalizing s with
  | nil => simp [traceOK, Valid]
  | cons u us ih => simp [traceOK, Valid, ih]

structure Record (S O : Type*) where
  states : List S
  last : S
  answer : O

def callOK (i : I) (r : Record S O) : Bool :=
  dom i && (traceOK step (init i) r.states r.last &&
    (decide (step r.last = none) && decide (decode r.last = some r.answer)))

def tableOK (node : Node) (rs : Fin n → Record S O) : Bool :=
  decide (∀ j : Fin n, callOK step init decode dom (input node j) (rs j) = true)

variable (solver : I → Part O)
    (domain_spec : ∀ i, dom i = true ↔ (solver i).Dom)

include domain_spec in
theorem table_spec (node : Node) (rs : Fin n → Record S O) :
    tableOK step init decode dom input node rs = true ↔
      ∀ j, (solver (input node j)).Dom ∧
        Accepted step init decode (input node j) (rs j).states (rs j).last (rs j).answer := by
  unfold tableOK
  trans (∀ j : Fin n, callOK step init decode dom (input node j) (rs j) = true)
  · exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  · apply forall_congr'
    intro j
    simp only [callOK, Bool.and_eq_true, decide_eq_true_eq, domain_spec, trace_spec, Accepted]

include domain_spec in
theorem table_exact
    (correct : ∀ i (h : (solver i).Dom),
      ∃ ys u, Accepted step init decode i ys u ((solver i).get h))
    (node : Node) (rs : Fin n → Record S O)
    (ok : tableOK step init decode dom input node rs = true) :
    ∀ j, ∃ h : (solver (input node j)).Dom,
      (rs j).answer = (solver (input node j)).get h := by
  intro j
  obtain ⟨h, accepted⟩ :=
    (table_spec step init decode dom input solver domain_spec node rs).mp ok j
  exact ⟨h, accepted_exact step init decode solver (input node j) h
    (correct (input node j) h) accepted⟩

end Q473.CE74.R1021.CallAudit
