import Q473Plus.Effect.AbelianQuery
import Q473Plus.Effect.StdGroupFunction

namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def totalGroupQuery (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I)) : Query R I :=
  .both (functionQuery one P G) (abelianQuery one P G)

theorem totalGroupQuery_spec (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I)) (c : R → k) (x : I → Ω) :
    holds c (totalGroupQuery one P G) x ↔
      ∃ _A : AddCommGroup (normCarrier c P x), ∀ a b d : normCarrier c P x,
        holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ a + b = d := by
  rw [totalGroupQuery, holds, functionQuery_spec one P G c x]
  constructor
  · rintro ⟨total, laws⟩
    choose op valid using fun a b => (total a b).exists
    have graph : ∀ a b d : normCarrier c P x,
        holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ op a b = d := by
      intro a b d
      exact ⟨fun hd => (total a b).unique (valid a b) hd, fun e => e ▸ valid a b⟩
    obtain ⟨comm, assoc, e, he⟩ := (abelianQuery_spec one P G c x op graph).mp laws
    choose neg inv using fun a => (he a).2
    let _ : Zero (normCarrier c P x) := ⟨e⟩
    let _ : Add (normCarrier c P x) := ⟨op⟩
    let _ : Neg (normCarrier c P x) := ⟨neg⟩
    let A : AddCommGroup (normCarrier c P x) := {
      add := op
      zero := e
      neg := neg
      add_assoc := assoc
      add_comm := comm
      zero_add := fun a => (he a).1
      add_zero := fun a => (comm a e).trans (he a).1
      neg_add_cancel := fun a => (comm (neg a) a).trans (inv a)
      nsmul := nsmulRec
      zsmul := zsmulRec }
    exact ⟨A, graph⟩
  · rintro ⟨A, graph⟩
    letI := A
    constructor
    · intro a b
      exact ⟨a + b, (graph a b _).mpr rfl, fun d hd => ((graph a b d).mp hd).symm⟩
    · apply (abelianQuery_spec one P G c x (· + ·) graph).mpr
      exact ⟨add_comm, add_assoc, 0, fun a => ⟨zero_add a, -a, add_neg_cancel a⟩⟩

end Q473Plus.Effect.Atlas.Query

