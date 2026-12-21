import MultTree

namespace Q473Plus.Effect.Payload.HilbertSingle

def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·))

theorem mem_binaryWords (n : ℕ) (l : List Bool) :
    l ∈ binaryWords n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => simp [binaryWords]
  | succ n ih =>
    cases l with
    | nil => simp [binaryWords]
    | cons b l => cases b <;> simp [binaryWords, ih]

theorem symbolic_tests_finite {R : Type} [CommRing R]
    (test : List Bool → R) (running : List Bool → Prop)
    (down : ∀ l b, running (l ++ [b]) → running l)
    (halts : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) (a : ℕ → Bool),
      ∃ n : ℕ, let l := List.ofFn (fun i : Fin n => a i.val)
               ¬ (running l ∧ followsTests f test l))
    (accept : List Bool → Prop) (visited : ∀ l, accept l → running l) :
    ∃ n : ℕ, ∀ (K : Type) [Field K] (f : R →+* K),
      (∃ l, accept l ∧ followsTests f test l) ↔
      ∃ l ∈ binaryWords n, accept l ∧ followsTests f test l := by
  obtain ⟨n,h⟩ := symbolic_tests_bound test running down halts
  refine ⟨n, ?_⟩
  intro K k f
  constructor
  · rintro ⟨l,hl,hf⟩
    exact ⟨l,(mem_binaryWords n l).mpr (h l (visited l hl) ⟨K,k,f,hf⟩),hl,hf⟩
  · rintro ⟨l,_,hl,hf⟩
    exact ⟨l,hl,hf⟩

#print axioms symbolic_tests_finite
end Q473Plus.Effect.Payload.HilbertSingle
