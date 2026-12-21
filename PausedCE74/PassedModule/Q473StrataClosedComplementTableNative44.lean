import Q473StrataClosedComplementDimNative42
import Q473StrataFiniteDimStrataNative31
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem closedComplementTableNative44 {X B : Scheme.{0}} [NoetherianSpace B]
    (p : X ⟶ B) (U : Set X)
    (seed : ∀ Z : Set B, IsClosed Z → IsIrreducible Z →
      ∃ V : Set B, IsOpen V ∧ (Z ∩ V).Nonempty ∧
        ∀ b ∈ V ∩ Z, ∀ c ∈ V ∩ Z,
          topologicalKrullDim ↥((fun x : ↥(Uᶜ : Set X) => p x.val) ⁻¹' {b}) =
          topologicalKrullDim ↥((fun x : ↥(Uᶜ : Set X) => p x.val) ⁻¹' {c})) :
    ∃ t : Finset (Set ↥B × Set ↥B),
      (∀ i ∈ t, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : B, ∃ i ∈ t, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ t, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2,
        topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) =
        topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {c}))) := by
  simp only [closedComplementDimNative42]
  exact finiteDimStrataNative31
    (fun b : B => topologicalKrullDim ↥((fun x : ↥(Uᶜ : Set X) => p x.val) ⁻¹' {b})) seed

#print axioms closedComplementTableNative44
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
