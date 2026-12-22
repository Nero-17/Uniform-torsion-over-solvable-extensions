import Q473Plus.Effect.TripleGroup
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
theorem groupSentence_group (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (S : Set (Fin r → Ω))
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (op : S → S → S) (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ op a b = d) :
    holds c (groupSentence one P G) (Empty.elim : Empty → Ω) ↔
      ∃ _A : AddCommGroup S, ∀ a b : S, a + b = op a b := by
  rw [groupSentence_spec one P G c S points op graph]
  constructor
  · rintro ⟨comm,assoc,e,he⟩
    choose neg inv using fun a => (he a).2
    let _ : Zero S := ⟨e⟩
    let _ : Add S := ⟨op⟩
    let _ : Neg S := ⟨neg⟩
    let A : AddCommGroup S := {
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
    exact ⟨A,fun _ _ => rfl⟩
  · rintro ⟨A,h⟩
    simp only [← h]
    exact ⟨add_comm,add_assoc,0,fun a => ⟨zero_add a,-a,add_neg_cancel a⟩⟩
end Q473Plus.Effect.Atlas.Query
