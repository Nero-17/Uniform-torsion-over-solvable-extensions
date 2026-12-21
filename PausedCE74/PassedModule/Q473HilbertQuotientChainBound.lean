import Q473HilbertChartDimensionUniversal
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory AlgebraicGeometry
attribute [local instance] specializationOrder

theorem hilbertQuotientChainBound473 {K : Type} [Field K] {m d n : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) {B : Scheme.{0}}
    (e : B ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) K ⧸ I)))
    (bound : topologicalKrullDim B ≤ d)
    (c : Fin (n + 1) → Spec (CommRingCat.of (MvPolynomial (Fin m) K ⧸ I)))
    (hc : StrictMono c) : n ≤ d := by
  have strict : StrictMono (fun i => e.inv (c i)) := by
    intro i j hij
    have hs : c j ⤳ c i := (hc hij).le
    refine lt_of_le_of_ne ?_ ?_
    · exact hs.map e.inv.continuous
    · exact fun he => (hc hij).ne (e.inv.isOpenEmbedding.injective he)
  let series : LTSeries (IrreducibleCloseds B) :=
    { length := n
      toFun := fun i => (irreducibleSetEquivPoints (α := B)).symm (e.inv (c i))
      step := fun i => (irreducibleSetEquivPoints (α := B)).symm.strictMono
        (strict Fin.castSucc_lt_succ) }
  have lower : (n : WithBot ℕ∞) ≤ topologicalKrullDim B :=
    le_iSup (fun t : LTSeries (IrreducibleCloseds B) => (t.length : WithBot ℕ∞)) series
  have finite : (n : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp (lower.trans bound)
  exact ENat.coe_le_coe.mp finite

#print axioms hilbertQuotientChainBound473
end Q473Plus.Effect.Payload
