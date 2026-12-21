import HilbertFrameAction

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

variable {I L : Type} {arity : I → Type} {n r : ℕ}
    (R : (Fin n → L) → ∀ i, Set (arity i → Fin r → L))
    (valid : (Fin n → L) → Prop)

def admissible (s : ∀ i, Set (arity i → Fin r → L)) : Prop :=
  ∃ x, valid x ∧ R x = s

/-- Semantic choice of an equation tuple. This gives no search algorithm. -/
noncomputable def code : {s // admissible R valid s} ↪ (Fin n → L) where
  toFun s := Classical.choose s.property
  inj' := by
    intro s t h
    apply Subtype.ext
    exact (Classical.choose_spec s.property).2.symm.trans
      ((congrArg R h).trans (Classical.choose_spec t.property).2)

theorem legal (s : {s // admissible R valid s}) :
    valid (code R valid s) :=
  (Classical.choose_spec s.property).1

theorem readback (s : {s // admissible R valid s}) :
    R (code R valid s) = s.val :=
  (Classical.choose_spec s.property).2

theorem encode_of_valid (inj : Set.InjOn R {x | valid x})
    (x : Fin n → L) (hx : valid x) :
    code R valid ⟨R x, x, hx, rfl⟩ = x :=
  inj (legal R valid _) hx (readback R valid ⟨R x, x, hx, rfl⟩)

theorem range_code (inj : Set.InjOn R {x | valid x}) :
    Set.range (code R valid) = {x | valid x} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact legal R valid s
  · intro hx
    exact ⟨⟨R x, x, hx, rfl⟩, encode_of_valid R valid inj x hx⟩

end Q473Plus.Effect.Payload.HilbertBoundedCode
