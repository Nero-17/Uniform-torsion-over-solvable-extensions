import Q473HilbertBranchOrder
open TopologicalSpace Order
namespace Q473Plus.Effect.Payload

theorem hilbertClosedRank473 {X : Type} [TopologicalSpace X] {d : ℕ}
    (rank : IrreducibleCloseds X → Fin (d + 1)) (mono : StrictMono rank)
    (chain : Fin (d + 1) → IrreducibleCloseds X) (strict : StrictMono chain) :
    topologicalKrullDim X = d := by
  let s : LTSeries (IrreducibleCloseds X) :=
    { length := d
      toFun := chain
      step := fun i => strict Fin.castSucc_lt_succ }
  change (⨆ t : LTSeries (IrreducibleCloseds X), (t.length : WithBot ℕ∞)) = d
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have h := Fintype.card_le_of_injective (rank ∘ t.toFun)
      (mono.injective.comp t.strictMono.injective)
    simp only [Fintype.card_fin] at h
    exact_mod_cast Nat.le_of_succ_le_succ h
  · exact le_iSup (fun t : LTSeries (IrreducibleCloseds X) => (t.length : WithBot ℕ∞)) s

end Q473Plus.Effect.Payload
