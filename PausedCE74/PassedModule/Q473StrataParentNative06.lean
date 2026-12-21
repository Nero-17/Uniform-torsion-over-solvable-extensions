import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry
private theorem occursLeNative06 {K : Type} [Field K] {a : Ranked K} {m j : ℕ}
    (tm : Tree a m) (occ : a.family.occurs j) : j ≤ m := by
  obtain ⟨z,hz,⟨v⟩⟩ := occ
  obtain ⟨fin,le⟩ := tm.sound z hz
  letI := fin
  exact le_trans (by simpa using Nat.card_le_card_of_injective v v.injective) le

theorem sameWitnessParentNative06 {K : Type} [Field K]
    (a outer inner : Ranked K) {m n q : ℕ}
    (toTree : Tree outer m) (tiTree : Tree inner n)
    (split : ∀ j, a.family.occurs j → outer.family.occurs j ∨
      ∃ k, inner.family.occurs k ∧ j ≤ k + q) :
    Tree a (max m (n + q)) := by
  refine Q473Plus.Effect.Payload.GeometricFamily.Ranked.Tree.node a (.finite (max m (n + q))) ?_ (fun _ => none) (max m (n + q)) rfl ?_
  · intro j hj
    rcases split j hj with out | ⟨k,inn,le⟩
    · exact .finite ((occursLeNative06 toTree out).trans (le_max_left _ _))
    · exact .finite (le.trans ((Nat.add_le_add_right (occursLeNative06 tiTree inn) q).trans
        (le_max_right _ _)))
  · intro z hz
    cases hz
end Q473Plus.Effect.FiniteProof.Strat23Support

