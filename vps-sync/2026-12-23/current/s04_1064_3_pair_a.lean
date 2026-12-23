import Mathlib

namespace Q473.CE74.FiniteTree1064

structure Rules (A : Type) where
  Prep : A → Type
  children : ∀ a, Prep a → List A
  Cert : A → Type
  combine : ∀ a (p : Prep a),
    ((i : Fin (children a p).length) → Cert ((children a p).get i)) → Cert a

/-- The index records the root, the exact certificate and the node count.
A preparation is internal to one node, so only recursive children enter the sum. -/
inductive Valid {A : Type} (R : Rules A) : (a : A) → R.Cert a → ℕ → Prop
  | node (a : A) (p : R.Prep a)
      (c : (i : Fin (R.children a p).length) → R.Cert ((R.children a p).get i))
      (n : Fin (R.children a p).length → ℕ)
      (sub : ∀ i, Valid R ((R.children a p).get i) (c i) (n i)) :
      Valid R a (R.combine a p c) ((∑ i, n i) + 1)

theorem finite_tree {A B : Type} (R : Rules A) (rank : A → B)
    (lt : B → B → Prop) (wf : WellFounded lt)
    (prepare : ∀ a, ∃ p : R.Prep a, ∀ b ∈ R.children a p, lt (rank b) (rank a))
    (root : A) : ∃ c : R.Cert root, ∃ n : ℕ, 0 < n ∧ Valid R root c n := by
  classical
  induction root using (InvImage.wf rank wf).induction with
  | h a ih =>
    obtain ⟨p, dec⟩ := prepare a
    have sub : ∀ i : Fin (R.children a p).length,
        ∃ c : R.Cert ((R.children a p).get i), ∃ n : ℕ,
          0 < n ∧ Valid R ((R.children a p).get i) c n :=
      fun i => ih _ (dec _ (List.get_mem _ i))
    choose c n h using sub
    exact ⟨R.combine a p c, (∑ i, n i) + 1, Nat.succ_pos _,
      Valid.node a p c n (fun i => (h i).2)⟩

end Q473.CE74.FiniteTree1064
#print axioms Q473.CE74.FiniteTree1064.finite_tree