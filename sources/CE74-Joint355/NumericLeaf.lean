import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

namespace Q473Plus.Effect.Payload

variable {X : Type*} {Z : Set X} {N : ℕ}

/-- The tuple consists of points of the given subset of the underlying space. -/
def NumericLeaf (Z : Set X) (N : ℕ) : Prop :=
  ¬ ∃ f : Fin (N + 1) → Z, Function.Injective f

theorem NumericLeaf.bound (cert : NumericLeaf Z N) : Z.ncard ≤ N := by
  classical
  by_cases h : Z.Finite
  · letI := h.fintype
    by_contra! larger
    have le : N + 1 ≤ Fintype.card Z := by
      change N < Nat.card ↥Z at larger
      rw [Nat.card_eq_fintype_card] at larger
      exact Nat.succ_le_of_lt larger
    let e := (Fin.castLEEmb le).trans (Fintype.equivFin Z).symm.toEmbedding
    exact cert ⟨e, e.injective⟩
  · haveI : Infinite ↥Z := Set.infinite_coe_iff.mpr h
    change Nat.card ↥Z ≤ N
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

theorem numericLeaf_of_finite (h : Z.Finite) (bound : Z.ncard ≤ N) :
    NumericLeaf Z N := by
  classical
  letI := h.fintype
  rintro ⟨f, hf⟩
  have le := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at le
  have card : Fintype.card Z ≤ N := by
    change Nat.card ↥Z ≤ N at bound
    rwa [Nat.card_eq_fintype_card] at bound
  exact Nat.not_succ_le_self N (le.trans card)

theorem numericLeaf_exists (h : Z.Finite) : ∃ N, NumericLeaf Z N :=
  ⟨Z.ncard, numericLeaf_of_finite h le_rfl⟩

end Q473Plus.Effect.Payload

