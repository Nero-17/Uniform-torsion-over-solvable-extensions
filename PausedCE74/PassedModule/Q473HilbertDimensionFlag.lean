import Q473HilbertChartDimensionUniversal
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry
attribute [local instance] specializationOrder

theorem hilbertDimensionFlag473 (W : Scheme.{0}) [Nonempty W] {d : ℕ}
    (lower : (d : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ c : Fin (d + 1) → IrreducibleCloseds W, StrictMono c := by
  cases d with
  | zero =>
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨fun _ => (irreducibleSetEquivPoints (α := W)).symm w, ?_⟩
    intro i j hij
    exact False.elim (hij.ne (Fin.ext (by omega)))
  | succ n =>
    have hex : ∃ t : LTSeries (IrreducibleCloseds W), n + 1 ≤ t.length := by
      by_contra! bad
      have high : topologicalKrullDim W ≤ (n : WithBot ℕ∞) := by
        change (⨆ t : LTSeries (IrreducibleCloseds W), (t.length : WithBot ℕ∞)) ≤ _
        refine iSup_le fun t => ?_
        have hf : (t.length : ℕ∞) ≤ (n : ℕ∞) :=
          ENat.coe_le_coe.mpr (Nat.le_of_lt_succ (bad t))
        exact WithBot.coe_le_coe.mpr hf
      have hn : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) :=
        WithBot.coe_le_coe.mp (lower.trans high)
      exact Nat.not_succ_le_self n (ENat.coe_le_coe.mp hn)
    obtain ⟨t, ht⟩ := hex
    let incl : Fin (n + 1 + 1) → Fin (t.length + 1) :=
      fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ ht)⟩
    have strict : StrictMono incl := by
      intro i j hij
      exact show i.val < j.val from hij
    exact ⟨t.toFun ∘ incl, t.strictMono.comp strict⟩

#print axioms hilbertDimensionFlag473
end Q473Plus.Effect.Payload
