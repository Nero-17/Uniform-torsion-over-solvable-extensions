import SearchProject19Wide
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query

variable {A C K : Type} [Encodable A] [Encodable C] [Field K]

structure Tests (K : Type) where
  base : Query K Empty
  forward : ℕ → Query K Empty
  backward : ℕ → Query K Empty
  total : Query K Empty
  single : Query K Empty
  outside : Query K Empty

def Tests.run (q : Tests K) (dec : Query K Empty → Bool) (n : ℕ) : Bool :=
  dec q.base && (List.range n).all (fun i => dec (q.forward i) && dec (q.backward i)) &&
    dec q.total && dec q.single && dec q.outside

def Tests.Valid (q : Tests K) (n : ℕ) : Prop :=
  let ok := fun p : Query K Empty => holds id p (Empty.elim : Empty → AlgebraicClosure K)
  ok q.base ∧ (∀ i < n, ok (q.forward i) ∧ ok (q.backward i)) ∧
    ok q.total ∧ ok q.single ∧ ok q.outside

theorem Tests.run_spec (q : Tests K) (dec : Query K Empty → Bool)
    (correct : ∀ p, dec p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K))
    (n : ℕ) : q.run dec n = true ↔ q.Valid n := by
  simp only [Tests.run, Tests.Valid, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, correct, and_assoc]

def read (test : A → A → List A → C → Bool) (a : A) (t : ℕ) :
    Option (A × List A) := do
  let (b,fs,c) ← Encodable.decode (α := A × List A × C) t
  if test a b fs c then some (b,fs) else none

theorem read_spec (test : A → A → List A → C → Bool) (a b : A)
    (fs : List A) (t : ℕ) (h : read test a t = some (b,fs)) :
    ∃ c : C, Encodable.decode (α := A × List A × C) t = some (b,fs,c) ∧
      test a b fs c = true := by
  unfold read at h
  obtain ⟨⟨b',fs',c⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
  change (if test a b' fs' c then some (b',fs') else none) = some (b,fs) at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨c, hd, ht⟩
  · contradiction

theorem read_emit (test : A → A → List A → C → Bool) (a b : A)
    (fs : List A) (c : C) (h : test a b fs c = true) :
    read test a (Encodable.encode (b,fs,c)) = some (b,fs) := by
  unfold read
  rw [Encodable.encodek]
  simp [h]

#print axioms Tests.run_spec
#print axioms read_spec
end Q473Plus.Effect.FiniteProof.Project19
