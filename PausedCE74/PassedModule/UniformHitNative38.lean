import RetainedHitNative31
import Q473StrataFiniteDimStrataNative31
import TreeActual72

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory Strat22 Topology TopologicalSpace
open Payload.GeometricFamily.Ranked

noncomputable def complementDimension38 {K : Type} [Field K] (G : GeometricFamily K)
    (D : Set ↥G.X) (b : G.B) :=
  topologicalKrullDim ↥(Subtype.val ⁻¹' Dᶜ : Set ↥(G.π ⁻¹' {b}))

theorem uniformHitNative38 {K : Type} [Field K] (G : GeometricFamily K)
    [IsIntegral G.B] [NoetherianSpace ↥G.B] [NoetherianSpace ↥G.X]
    (D : Set ↥G.X) (W : G.B.Opens) (hw : genericPoint G.B ∈ W)
    (drop : complementDimension38 G D (genericPoint G.B) < (size G).1.pred)
    (seed : ∀ Z : Set ↥G.B, IsClosed Z → IsIrreducible Z →
      ∃ U : Set ↥G.B, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        ∀ b ∈ U ∩ Z, ∀ c ∈ U ∩ Z, complementDimension38 G D b = complementDimension38 G D c) :
    ∃ V : G.B.Opens, genericPoint G.B ∈ V ∧ V ≤ W ∧
      ∀ (C : GeometricFamily K) (p : C.X ⟶ G.B),
        (∀ y : C.X, p y ∈ V) → HitFibreNative17 G C p D := by
  obtain ⟨V,hv,sub,hits⟩ := retainedHitNative31 G.π W hw D (size G).1.pred drop
    (finiteDimStrataNative31 (complementDimension38 G D) seed)
  refine ⟨V,hv,sub,?_⟩
  intro C p inside y
  refine ⟨inferInstance,?_⟩
  intro Z _ large
  exact hits (p y) (inside y) G.total Z large

#print axioms uniformHitNative38
end Q473Plus.Effect.FiniteProof.Strat23Support

