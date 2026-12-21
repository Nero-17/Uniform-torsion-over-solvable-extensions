import Q473HilbertJointDirect

namespace Q473Plus.Effect.Payload

def hilbertListTest473 {A : Type} [Encodable A] (accept : List A → Bool)
    (i : ℕ) : Bool :=
  match (Encodable.decode i : Option (List A)) with
  | none => false
  | some ys => accept ys

theorem hilbertListFirst473 {A : Type} [Encodable A] (accept : List A → Bool)
    (xs : List A) (hit : accept xs = true) :
    hilbertListTest473 accept (Encodable.encode xs) = true ∧
    ∃ i ≤ Encodable.encode xs, (∃ ys : List A,
      (Encodable.decode i : Option (List A)) = some ys ∧ accept ys = true) ∧
      ∀ j < i, hilbertListTest473 accept j = false := by
  have yes : hilbertListTest473 accept (Encodable.encode xs) = true := by
    simpa only [hilbertListTest473, Encodable.encodek] using hit
  have ex : ∃ i, hilbertListTest473 accept i = true := ⟨_, yes⟩
  refine ⟨yes, Nat.find ex, Nat.find_min' ex yes, ?_, ?_⟩
  · have extract : ∀ i : ℕ, hilbertListTest473 accept i = true →
        ∃ ys : List A, (Encodable.decode i : Option (List A)) = some ys ∧ accept ys = true := by
      intro i h
      unfold hilbertListTest473 at h
      cases e : (Encodable.decode i : Option (List A)) with
      | none =>
        rw [e] at h
        contradiction
      | some ys =>
        rw [e] at h
        exact ⟨ys, rfl, h⟩
    exact extract (Nat.find ex) (Nat.find_spec ex)
  · intro j hj
    have h : hilbertListTest473 accept j ≠ true := Nat.find_min ex hj
    cases e : hilbertListTest473 accept j with
    | false => rfl
    | true => exact (h e).elim

end Q473Plus.Effect.Payload


