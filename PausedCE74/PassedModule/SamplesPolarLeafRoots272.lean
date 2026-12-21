import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafRoots272 {M : Type} [Field M] {a : ℕ}
    (P : (Fin a → M) → Prop) (f : Fin a → Polynomial M)
    (nz : ∀ i, f i ≠ 0)
    (root : ∀ y, P y → ∀ i, (f i).eval (y i) = 0) :
    Finite {y // P y} := by
  classical
  let encode : {y // P y} → ∀ i, ↥((f i).roots.toFinset) :=
    fun y i => ⟨y.val i, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz i)]
      exact root y.val y.property i⟩
  apply Finite.of_injective encode
  intro y z h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

#print axioms polarLeafRoots272
end Q473Plus.Effect.Payload
