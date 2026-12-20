import SearchLift21Raw

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem roots21 {Ω : Type} [Field Ω] (d : ℕ) (L : (Fin 1 → Ω) → Prop)
    (p : Polynomial Ω) (nz : p ≠ 0) (le : p.natDegree ≤ d)
    (root : ∀ y, L y → p.eval (y 0) = 0) :
    Finite {y // L y} ∧ Nat.card {y // L y} ≤ d := by
  classical
  let f : {y // L y} → ↥p.roots.toFinset := fun y =>
    ⟨y.val 0, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (root y.val y.property))⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact congrArg Subtype.val h
  refine ⟨Finite.of_injective f hi, ?_⟩
  calc
    Nat.card {y // L y} ≤ Nat.card ↥p.roots.toFinset := Nat.card_le_card_of_injective f hi
    _ = p.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ ≤ d := le

#print axioms roots21
end Q473Plus.Effect.FiniteProof.Lift19
