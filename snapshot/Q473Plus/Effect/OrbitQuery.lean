import Q473Plus.Effect.FrameSearch
namespace Q473Plus.Effect.Atlas

inductive Query (R : Type) : Type → Type 1 where
  | atom {I : Type} (a : Test R I) : Query R I
  | imp {I : Type} (a b : Query R I) : Query R I
  | both {I : Type} (a b : Query R I) : Query R I
  | all {I : Type} (n : ℕ) (a : Query R (Fin n ⊕ I)) : Query R I
  | some {I : Type} (n : ℕ) (a : Query R (Fin n ⊕ I)) : Query R I

namespace Query
variable {R I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def holds (c : R → k) : {I : Type} → Query R I → (I → Ω) → Prop
  | _, .atom a, x => a.holds c x
  | _, .imp a b, x => holds c a x → holds c b x
  | _, .both a b, x => holds c a x ∧ holds c b x
  | _, .all _ a, x => ∀ y, holds c a (Sum.elim y x)
  | _, .some _ a, x => ∃ y, holds c a (Sum.elim y x)

def rename : {I J : Type} → (I → J) → Query R I → Query R J
  | _, _, f, .atom a => .atom (a.relabel f)
  | _, _, f, .imp a b => .imp (rename f a) (rename f b)
  | _, _, f, .both a b => .both (rename f a) (rename f b)
  | _, _, f, .all n a => .all n (rename (Sum.map id f) a)
  | _, _, f, .some n a => .some n (rename (Sum.map id f) a)

theorem holds_rename (c : R → k) (f : I → J) (a : Query R I) (x : J → Ω) :
    holds c (rename f a) x ↔ holds c a (x ∘ f) := by
  induction a generalizing J with
  | atom t => exact Test.holds_relabel f c x t
  | imp a b ha hb => simp only [rename,holds,ha,hb]
  | both a b ha hb => simp only [rename,holds,ha,hb]
  | all n a h =>
    simp only [rename,holds,h]
    apply forall_congr'
    intro y
    have e : (Sum.elim y x) ∘ Sum.map id f = Sum.elim y (x ∘ f) := by
      funext i; cases i <;> rfl
    rw [e]
  | some n a h =>
    simp only [rename,holds,h]
    apply exists_congr
    intro y
    have e : (Sum.elim y x) ∘ Sum.map id f = Sum.elim y (x ∘ f) := by
      funext i; cases i <;> rfl
    rw [e]
end Query
end Q473Plus.Effect.Atlas
