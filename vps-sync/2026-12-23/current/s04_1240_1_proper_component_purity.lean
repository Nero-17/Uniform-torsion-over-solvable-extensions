import Mathlib
import Q473Plus.Effect.ProperGraph

namespace Q473.ProperComponent1240
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Order
open Q473Plus.Effect Q473Plus.Effect.Payload

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- This applies in particular to the inclusion of an open irreducible
component. The base change need not itself be an open immersion. -/
theorem proper_component_purity {X Y C : Scheme.{0}} (f : X ⟶ Y)
    [IsProper f] (i : C ⟶ Y) [IrreducibleSpace C]
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)) :
    IsHomeomorph (pullback.snd f i) ∧ IrreducibleSpace ↥(pullback f i) ∧
      ∀ A ∈ irreducibleComponents ↥(pullback f i),
      ∀ B ∈ irreducibleComponents ↥(pullback f i),
        topologicalKrullDim A = topologicalKrullDim B := by
  have hp (L : Type) [Field L] [IsAlgClosed L] :
      Function.Bijective (fun g : Spec (.of L) ⟶ pullback f i => g ≫ pullback.snd f i) := by
    constructor
    · intro a b hab
      change a ≫ pullback.snd f i = b ≫ pullback.snd f i at hab
      apply pullback.hom_ext
      · apply (points L).1
        change (a ≫ pullback.fst f i) ≫ f = (b ≫ pullback.fst f i) ≫ f
        simpa only [Category.assoc, pullback.condition] using congrArg (fun z => z ≫ i) hab
      · exact hab
    · intro y
      obtain ⟨x, hx⟩ := (points L).2 (y ≫ i)
      change x ≫ f = y ≫ i at hx
      exact ⟨pullback.lift x y hx, pullback.lift_snd _ _ _⟩
  let p := pullback.snd f i
  letI : IsProper p := by unfold p; infer_instance
  letI : UniversallyInjective p := geometric_injective p (fun L _ _ => (hp L).1)
  letI : Surjective p := geometric_surjective p (fun L _ _ => (hp L).2)
  let e : ↥(pullback f i) ≃ₜ C :=
    (Equiv.ofBijective p ⟨p.injective, p.surjective⟩).toHomeomorphOfContinuousClosed
      p.continuous p.isClosedMap
  letI : IrreducibleSpace ↥(pullback f i) := e.irreducibleSpace_iff.mpr inferInstance
  refine ⟨e.isHomeomorph, inferInstance, ?_⟩
  intro A hA B hB
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hA hB
  rw [hA, hB]

end Q473.ProperComponent1240
