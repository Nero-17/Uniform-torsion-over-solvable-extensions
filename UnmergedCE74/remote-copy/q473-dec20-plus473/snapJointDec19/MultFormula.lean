import MultLeaves

namespace Q473Plus.Effect.Payload.HilbertSingle

variable {R : Type} [CommRing R]

theorem branchTests_finite (test : List Bool → R) (l : List Bool) (b : Bool) :
    (branchTests test l b).Finite := by
  apply ((Set.finite_Iic l.length).image (fun n => test (l.take n))).subset
  rintro x ⟨u,v,rfl,rfl⟩
  exact ⟨u.length, by simp, by simp⟩

theorem symbolic_formula (test : List Bool → R) (running : List Bool → Prop)
    (down : ∀ l b, running (l ++ [b]) → running l)
    (halts : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) (a : ℕ → Bool),
      ∃ n : ℕ, let l := List.ofFn (fun i : Fin n => a i.val)
               ¬ (running l ∧ followsTests f test l))
    (accept : List Bool → Prop) (visited : ∀ l, accept l → running l) :
    ∃ clauses : Finset (Finset R × Finset R), ∀ (K : Type) [Field K] (f : R →+* K),
      (∃ l, accept l ∧ followsTests f test l) ↔
      ∃ p ∈ clauses, (∀ x ∈ p.1, f x = 0) ∧ (∀ x ∈ p.2, f x ≠ 0) := by
  classical
  obtain ⟨n,h⟩ := symbolic_tests_finite test running down halts accept visited
  let clause := fun l => ((branchTests_finite test l true).toFinset,
    (branchTests_finite test l false).toFinset)
  refine ⟨((binaryWords n).toFinset.filter accept).image clause, ?_⟩
  intro K k f
  rw [h K f]
  constructor
  · rintro ⟨l,hl,ha,hf⟩
    refine ⟨clause l, Finset.mem_image.mpr ⟨l, by simp [hl,ha], rfl⟩, ?_⟩
    simpa [clause, followsTests] using hf
  · rintro ⟨p,hp,hf⟩
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hl
    exact ⟨l,List.mem_toFinset.mp hm,ha,by simpa [clause, followsTests] using hf⟩

#print axioms symbolic_formula
end Q473Plus.Effect.Payload.HilbertSingle
