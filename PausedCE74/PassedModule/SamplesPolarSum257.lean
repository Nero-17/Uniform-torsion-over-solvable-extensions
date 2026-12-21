import SamplesPolarProject256
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

theorem polarSum257 {X Y : Type} {n : ℕ} (P : Fin n → Y → Prop)
    (e : X ↪ (Σ j, {y // P j y})) (b : Fin n → ℕ)
    (fin : ∀ j, Finite {y // P j y}) (cap : ∀ j, Nat.card {y // P j y} ≤ b j) :
    Finite X ∧ Nat.card X ≤ ∑ j, b j := by
  classical
  letI : ∀ j, Fintype {y // P j y} := fun j => @Fintype.ofFinite _ (fin j)
  haveI : Finite X := Finite.of_injective e e.injective
  letI : Fintype X := Fintype.ofFinite X
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective e e.injective).trans ?_
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Nat.card_eq_fintype_card] using cap j

#print axioms polarSum257
end Q473Plus.Effect.FiniteProof.Leaf19
