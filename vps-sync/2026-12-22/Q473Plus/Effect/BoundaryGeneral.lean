import Q473Plus.Effect.CompactFibre
import Q473Plus.Effect.CompactBoundary
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k E : Type} [Field k] [Field E] {F : GeometricFamily k}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem FibreAt.of_boundary (gt : F.FibreAt E)
    {B M U : Scheme.{0}} (q : U ⟶ B) [Surjective q]
    (i : U ⟶ F.X) (u : B ⟶ F.B) (w : i ≫ F.π = q ≫ u)
    [IsImmersion (pullback.lift i q w)]
    (π : M ⟶ B) (j : U ⟶ M) [IsOpenImmersion j] (e : j ≫ π = q)
    (b : Spec (CommRingCat.of E) ⟶ B)
    [GeometricallyIntegral q] [IsReduced (pullback π b)]
    (r : ℕ) (lower : ∀ V ∈ irreducibleComponents ↥(pullback π b), r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥((pullback.fst π b) ⁻¹' (Set.range j)ᶜ) < r) [Smooth π] [IsProper π]
    {I : Type} [Fintype I] (g : pullback π b ⟶ projective I)
    [IsClosedImmersion (prod.lift (pullback.snd π b) g)]
    (n : ℕ) (hn : 0 < n) (dim : topologicalKrullDim ↥(pullback π b) = n) :
    letI : GeometricallyIntegral (j ≫ π) := by rw [e]; infer_instance
    letI := fibre_integral_of_boundary π j b r lower drop
    ∃ D, fixedCanonical (pullback.snd π b) D ∧ ratioDimension (pullback.snd π b) D = n := by
  have gi : GeometricallyIntegral (j ≫ π) := by rw [e];infer_instance
  have := fibre_integral_of_boundary π j b r lower drop
  exact gt.compactification q i u w π j e b g n hn dim
#print axioms FibreAt.of_boundary
end Q473Plus.Effect.Payload.GeometricFamily
