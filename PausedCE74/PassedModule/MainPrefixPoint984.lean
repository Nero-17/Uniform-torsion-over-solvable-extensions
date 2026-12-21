import MainUnitTest984
import MainOverlapParameters984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem mainPrefixPoint984 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {n c d : ℕ} (y : Fin (c+d) → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c)) :
    let shift := fun p : Formula K (Fin n ⊕ Fin c) => p.relabel (Sum.map id (Fin.castAdd d))
    let z := y ∘ Fin.castAdd d
    (E.map shift).map (specializeGraphParameter y) = E.map (specializeGraphParameter z) ∧
    specializeGraphParameter y (shift w) = specializeGraphParameter z w ∧
    (Query.holds id (sectionPointQuery (E.map shift) (shift w)) (algebraMap L Ω ∘ y) ↔
     Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z)) := by
  let shift := fun p : Formula K (Fin n ⊕ Fin c) => p.relabel (Sum.map id (Fin.castAdd d))
  let z := y ∘ Fin.castAdd d
  have one (p : Formula K (Fin n ⊕ Fin c)) :
      specializeGraphParameter y (shift p) = specializeGraphParameter z p := by
    simp only [shift,z,specializeGraphParameter_relabel]
  have all : (E.map shift).map (specializeGraphParameter y) = E.map (specializeGraphParameter z) := by
    rw [List.map_map]
    exact congrArg (fun f => E.map f) (funext one)
  refine ⟨all,one w,?_⟩
  rw [mainPointInverse984,mainPointInverse984,all,one]

#print axioms mainPrefixPoint984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
