import MultSaturation

namespace Q473Plus.Effect.Payload.HilbertSingle

variable {R : Type} [CommRing R] (d : ℕ)

theorem saturation_symbolic_formula
    (I J : ∀ (K : Type) [Field K], (R →+* K) → Ideal (MvPolynomial (Fin d) K))
    (test : List Bool → R) (running : List Bool → Prop)
    (down : ∀ l b, running (l ++ [b]) → running l)
    (stageEnd : ℕ → ℕ)
    (continues : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) n (l : List Bool),
      l.length = stageEnd n → running l → followsTests f test l →
      ∃ x ∈ satStep (I K f) (J K f) (n+1), x ∉ satStep (I K f) (J K f) n)
    (accept : List Bool → Prop) (visited : ∀ l, accept l → running l) :
    ∃ clauses : Finset (Finset R × Finset R), ∀ (K : Type) [Field K] (f : R →+* K),
      (∃ l, accept l ∧ followsTests f test l) ↔
      ∃ p ∈ clauses, (∀ x ∈ p.1, f x = 0) ∧ (∀ x ∈ p.2, f x ≠ 0) := by
  apply symbolic_formula test running down _ accept visited
  intro K k ka f a
  obtain ⟨n,h⟩ := saturation_stops (I K f) (J K f)
  refine ⟨stageEnd n, ?_⟩
  dsimp only
  intro live
  obtain ⟨hr,hf⟩ := live
  obtain ⟨x,hx,hn⟩ := continues K f n (List.ofFn (fun i : Fin (stageEnd n) => a i.val)) (by simp) hr hf
  exact hn (h hx)

#print axioms saturation_symbolic_formula
end Q473Plus.Effect.Payload.HilbertSingle

