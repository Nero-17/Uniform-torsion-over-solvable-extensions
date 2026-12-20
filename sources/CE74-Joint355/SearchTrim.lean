import SearchExpand

namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def trimPush (a : Formula R I) (k : List (Formula R I) → Test R I) :
    List (Formula R I) → Test R I
  | [] => .disj (.conj (.zero a) (k [])) (.conj (.neg (.zero a)) (k [a]))
  | b :: t => k (a :: b :: t)

def trimCoeffs : List (Formula R I) → (List (Formula R I) → Test R I) → Test R I
  | [], k => k []
  | a :: t, k => trimCoeffs t (trimPush a k)

theorem trimCoeffs_spec (c : R → F) (x : I → Ω) (l : List (Formula R I)) :
    ∃ q : List (Formula R I), coeffPoly c x l = coeffPoly c x q ∧
      q.length ≤ l.length ∧
      (q = [] ∨ ∃ u : List (Formula R I), ∃ a : Formula R I, q = u ++ [a] ∧
        MvPolynomial.aeval x (a.poly c) ≠ 0) ∧
      ∀ k, (trimCoeffs l k).holds c x ↔ (k q).holds c x := by
  induction l with
  | nil => exact ⟨[], rfl, le_rfl, Or.inl rfl, fun _ => Iff.rfl⟩
  | cons a t ih =>
    obtain ⟨q, hp, hl, hn, hk⟩ := ih
    cases q with
    | nil =>
      by_cases h : MvPolynomial.aeval x (a.poly c) = 0
      · refine ⟨[], ?_, Nat.zero_le _, Or.inl rfl, ?_⟩
        · simp [coeffPoly, hp, h]
        · intro k
          rw [trimCoeffs, hk]
          simp [trimPush, Test.holds, h]
      · refine ⟨[a], ?_, Nat.succ_le_succ hl, Or.inr ⟨[], a, rfl, h⟩, ?_⟩
        · simp only [coeffPoly, hp]
        · intro k
          rw [trimCoeffs, hk]
          simp [trimPush, Test.holds, h]
    | cons b s =>
      refine ⟨a :: b :: s, ?_, Nat.succ_le_succ hl, Or.inr ?_, ?_⟩
      · simp only [coeffPoly, hp]
      · obtain ⟨u, z, hu, hz⟩ := hn.resolve_left (by simp)
        exact ⟨a :: u, z, congrArg (List.cons a) hu, hz⟩
      · intro k
        exact hk (trimPush a k)

#print axioms trimCoeffs_spec
end Q473Plus.Effect.FiniteProof
