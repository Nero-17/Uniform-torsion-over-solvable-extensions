import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem std_group_transport {A B : Type} (e : A ≃ B)
    (P : A → A → A → Prop) (Q : B → B → B → Prop)
    (h : ∀ a b d, Q (e a) (e b) (e d) ↔ P a b d) :
    (∃ _ : AddCommGroup A, ∀ a b d : A, P a b d ↔ a + b = d) →
      ∃ _ : AddCommGroup B, ∀ a b d : B, Q a b d ↔ a + b = d := by
  rintro ⟨inst,hP⟩
  letI : AddCommGroup A := inst
  letI : AddCommGroup B := e.symm.addCommGroup
  refine ⟨inferInstance,?_⟩
  intro a b d
  change Q a b d ↔ e (e.symm a + e.symm b) = d
  rw [← e.symm.injective.eq_iff, e.symm_apply_apply]
  simpa only [e.apply_symm_apply] using
    (h (e.symm a) (e.symm b) (e.symm d)).trans (hP _ _ _)

theorem std_group_transport_divisible {A B : Type} (e : A ≃ B)
    (P : A → A → A → Prop) (Q : B → B → B → Prop)
    (h : ∀ a b d, Q (e a) (e b) (e d) ↔ P a b d) (D : ℕ) :
    (∃ _A : AddCommGroup A, (∀ a b d : A, P a b d ↔ a + b = d) ∧
      ∀ i : Fin D, Function.Surjective fun a : A => (i.val+1) • a) →
      ∃ _B : AddCommGroup B, (∀ a b d : B, Q a b d ↔ a + b = d) ∧
        ∀ i : Fin D, Function.Surjective fun b : B => (i.val+1) • b := by
  rintro ⟨inst,hP,sur⟩
  letI : AddCommGroup A := inst
  letI : AddCommGroup B := e.symm.addCommGroup
  refine ⟨inferInstance,?_,?_⟩
  · intro a b d
    change Q a b d ↔ e (e.symm a + e.symm b) = d
    rw [← e.symm.injective.eq_iff,e.symm_apply_apply]
    simpa only [e.apply_symm_apply] using
      (h (e.symm a) (e.symm b) (e.symm d)).trans (hP _ _ _)
  · have add (a b : A) : e (a + b) = e a + e b := by
      change e (a + b) = e (e.symm (e a) + e.symm (e b))
      rw [e.symm_apply_apply,e.symm_apply_apply]
    have mul (a : A) (n : ℕ) : e ((n+1) • a) = (n+1) • e a := by
      induction n with
      | zero => simp
      | succ n ih =>
        conv_lhs => rw [succ_nsmul,add,ih]
        conv_rhs => rw [succ_nsmul]
    intro i b
    obtain ⟨a,ha⟩ := sur i (e.symm b)
    change (i.val+1) • a = e.symm b at ha
    exact ⟨e a, (mul a i.val).symm.trans ((congrArg e ha).trans (e.apply_symm_apply b))⟩

end Q473Plus.Effect.Atlas.Query

