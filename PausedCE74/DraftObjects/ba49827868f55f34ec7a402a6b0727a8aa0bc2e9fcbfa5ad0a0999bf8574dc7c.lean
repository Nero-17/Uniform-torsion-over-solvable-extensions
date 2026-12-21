import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafDegree280 {M : Type*} [Field M] {a : ℕ}
    (P : (Fin a → M) → Prop) (f : Fin a → Polynomial M)
    (ne : ∀ i, f i ≠ 0) (vanish : ∀ y, P y → ∀ i, Polynomial.eval (y i) (f i) = 0) :
    Nat.card {y // P y} ≤ ∏ i, (f i).natDegree := by
  classical
  let R := fun i => (f i).roots.toFinset
  let encode : {y // P y} → ((i : Fin a) → ↥(R i)) :=
    fun y i => ⟨y.val i, by
      change y.val i ∈ (f i).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (ne i)]
      exact vanish y.val y.property i⟩
  have hinj : Function.Injective encode := by
    intro y z h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  haveI : Finite {y // P y} := Finite.of_injective encode hinj
  letI : Fintype {y // P y} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective encode hinj).trans ?_
  rw [Fintype.card_pi]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  rw [Fintype.card_coe]
  exact (Multiset.toFinset_card_le (f i).roots).trans (Polynomial.card_roots' (f i))

#print axioms polarLeafDegree280
end Q473Plus.Effect.Payload
