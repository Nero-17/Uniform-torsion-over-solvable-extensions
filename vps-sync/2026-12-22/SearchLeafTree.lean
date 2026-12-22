import SearchLeaf

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))

include ho correct in
theorem fibreLeaf_complete (q : Query R (Fin r ⊕ Fin p)) (d : ℕ)
    (h : ∀ x : Fin p → Ω,
      let Y := {v : Fin r → Ω // holds c q (Sum.elim v x)}
      Finite Y ∧ Nat.card Y ≤ d) :
    solve (fibreLeaf one q d) = true := by
  apply (correct _).mpr
  apply (fibreLeaf_spec c one ho q d).mpr
  rintro x z ⟨mem,inj⟩
  obtain ⟨fin,le⟩ := h x
  let e : Fin (d+1) → {v : Fin r → Ω // holds c q (Sum.elim v x)} :=
    fun i => ⟨fun j => z (i,j),mem i⟩
  have ie : Function.Injective e := fun _ _ h => inj (congrArg Subtype.val h)
  exact (Nat.not_succ_le_self d) ((by simpa using Nat.card_le_card_of_injective e ie :
    d+1 ≤ Nat.card {v : Fin r → Ω // holds c q (Sum.elim v x)}).trans le)

include ho correct in
theorem fibreLeaf_tree {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool) (x : α)
    (q : Query R (Fin r ⊕ Fin p)) (d : ℕ)
    (leaf : verify x (.leaf d) 0 = solve (fibreLeaf one q d))
    (h : ∀ a : Fin p → Ω,
      let Y := {v : Fin r → Ω // holds c q (Sum.elim v a)}
      Finite Y ∧ Nat.card Y ≤ d) :
    ∃ n, Derives (readPlans (parseCode verify)) (x,n) := by
  apply emit_code verify x (.leaf d) 0 (leaf.trans (fibreLeaf_complete c one ho solve correct q d h))
  simp [plans,Machine.support]

#print axioms fibreLeaf_tree
end Q473Plus.Effect.FiniteProof
