import MultFormula

namespace Q473Plus.Effect.Payload.HilbertSingle

theorem ideal_chain_stall {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : ℕ → Ideal A) (inc : Monotone I) : ∃ n, I (n+1) ≤ I n := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (⨆ n, I n : Ideal A)
  have bound (t : Finset A) (ht : ∀ x ∈ t, x ∈ ⨆ n, I n) :
      ∃ n, ∀ x ∈ t, x ∈ I n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x t hx ih =>
      obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed I inc.directed_le).mp
        (ht x (Finset.mem_insert_self _ _))
      obtain ⟨j,hj⟩ := ih (fun y hy => ht y (Finset.mem_insert_of_mem hy))
      refine ⟨max i j, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact inc (le_max_left i j) hi
      · exact inc (le_max_right i j) (hj y hy)
  obtain ⟨n,hn⟩ := bound s (by
    intro x hx
    rw [← hs]
    exact Submodule.subset_span hx)
  refine ⟨n,(le_iSup I (n+1)).trans ?_⟩
  rw [← hs]
  exact Submodule.span_le.mpr (fun x hx => hn x hx)

theorem growing_ideal_formula {R : Type} [CommRing R] (d : ℕ)
    (test : List Bool → R) (running : List Bool → Prop)
    (down : ∀ l b, running (l ++ [b]) → running l)
    (I : ∀ (K : Type) [Field K], (R →+* K) → List Bool → Ideal (MvPolynomial (Fin d) K))
    (grow : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) l b,
      running (l ++ [b]) → followsTests f test (l ++ [b]) →
      I K f l ≤ I K f (l ++ [b]) ∧ ∃ x ∈ I K f (l ++ [b]), x ∉ I K f l)
    (accept : List Bool → Prop) (visited : ∀ l, accept l → running l) :
    ∃ clauses : Finset (Finset R × Finset R), ∀ (K : Type) [Field K] (f : R →+* K),
      (∃ l, accept l ∧ followsTests f test l) ↔
      ∃ p ∈ clauses, (∀ x ∈ p.1, f x = 0) ∧ (∀ x ∈ p.2, f x ≠ 0) := by
  apply symbolic_formula test running down _ accept visited
  intro K k ka f a
  by_contra h
  let path := fun n : ℕ => List.ofFn (fun i : Fin n => a i.val)
  have live (n : ℕ) : running (path n) ∧ followsTests f test (path n) := by
    by_contra hn
    exact h ⟨n,hn⟩
  have step (n : ℕ) : I K f (path n) < I K f (path (n+1)) := by
    have e : path (n+1) = path n ++ [a n] := by
      unfold path
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hv := live (n+1)
    rw [e] at hv ⊢
    obtain ⟨le,x,hx,hn⟩ := grow K f (path n) (a n) hv.1 hv.2
    exact lt_of_le_not_ge le (fun back => hn (back hx))
  obtain ⟨n,hn⟩ := ideal_chain_stall (fun n => I K f (path n))
    (monotone_nat_of_le_succ (fun n => (step n).le))
  exact (step n).not_ge hn

#print axioms growing_ideal_formula
end Q473Plus.Effect.Payload.HilbertSingle
