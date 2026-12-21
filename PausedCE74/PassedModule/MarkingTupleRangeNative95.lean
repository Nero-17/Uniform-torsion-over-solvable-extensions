import Mathlib
namespace Q473Plus.Lie.Grid.Model
variable {P I E : Type*}

def tupleQuotientToRange95 (f : P → I → E) :
    Quotient (Setoid.ker f) → Set.range f :=
  Quotient.lift (fun p : P => (⟨f p,p,rfl⟩ : Set.range f)) (by
    intro p q hpq
    exact Subtype.ext hpq)

noncomputable def tupleQuotientEquivRange95 (f : P → I → E) :
    Quotient (Setoid.ker f) ≃ Set.range f :=
  Equiv.ofBijective (tupleQuotientToRange95 f) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro p q hpq
      apply Quotient.sound
      change f p = f q
      exact congrArg Subtype.val hpq
    · rintro ⟨y,p,rfl⟩
      exact ⟨Quotient.mk (Setoid.ker f) p,rfl⟩)

theorem tupleQuotientEquivRange95_mk (f : P → I → E) (p : P) :
    tupleQuotientEquivRange95 f (Quotient.mk (Setoid.ker f) p) =
      (⟨f p,p,rfl⟩ : Set.range f) := rfl

#print axioms tupleQuotientEquivRange95
end Q473Plus.Lie.Grid.Model
