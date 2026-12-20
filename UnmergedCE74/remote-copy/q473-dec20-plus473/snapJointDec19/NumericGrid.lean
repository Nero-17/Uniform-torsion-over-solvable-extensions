import Q473Plus.Effect.RootInjective
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

namespace Q473Plus.Effect.Payload

theorem numericGrid {L ι : Type*} [Field L] [Fintype ι]
    (p : ι → Polynomial L) (hp : ∀ i, p i ≠ 0)
    (pts : Set (ι → L)) (roots : ∀ x ∈ pts, ∀ i, (p i).IsRoot (x i)) :
    pts.Finite ∧ pts.ncard ≤ ∏ i, (p i).natDegree := by
  classical
  let grid : Finset (ι → L) := Fintype.piFinset fun i => (p i).roots.toFinset
  have sub : pts ⊆ (↑grid : Set (ι → L)) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hp i)).mpr (roots x hx i))
  refine ⟨grid.finite_toSet.subset sub, ?_⟩
  calc
    pts.ncard ≤ (↑grid : Set (ι → L)).ncard := Set.ncard_le_ncard sub grid.finite_toSet
    _ = grid.card := Set.ncard_coe_finset _
    _ = ∏ i, (p i).roots.toFinset.card := by simp [grid, Fintype.card_piFinset]
    _ ≤ ∏ i, (p i).natDegree := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      intro i _
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

end Q473Plus.Effect.Payload

