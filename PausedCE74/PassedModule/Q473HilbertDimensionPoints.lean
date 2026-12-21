import Q473HilbertDimensionFlag
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory
attribute [local instance] specializationOrder

theorem hilbertDimensionPoints473 {X W : Scheme.{0}} (S : Closeds X)
    (j : W ⟶ (vanishingIdeal S).subscheme) [IsOpenImmersion j] [Nonempty W]
    {d : ℕ} (lower : (d : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ x : Fin (d + 1) → (vanishingIdeal S).subscheme, ∀ i : Fin d,
        x i.succ ⤳ x i.castSucc ∧ x i.castSucc ≠ x i.succ := by
  obtain ⟨c, hc⟩ := hilbertDimensionFlag473 W lower
  let x : Fin (d + 1) → W := fun k => irreducibleSetEquivPoints (α := W) (c k)
  have strict : StrictMono x := (irreducibleSetEquivPoints (α := W)).strictMono.comp hc
  refine ⟨fun k => j (x k), ?_⟩
  intro i
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hs : x i.succ ⤳ x i.castSucc := (strict hi).le
  exact ⟨hs.map j.continuous, fun h => (strict hi).ne (j.isOpenEmbedding.injective h)⟩

#print axioms hilbertDimensionPoints473
end Q473Plus.Effect.Payload
