import Q473Plus.Effect.TensorFrameImage
import Q473Plus.Effect.PositiveWord
import Q473Plus.Effect.TransportProduct
import Q473Plus.Effect.AlgebraicSections
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
open UniformBombieriLang.BirationalTypes
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [CharZero k]
  (π : X ⟶ Spec (CommRingCat.of k))

/-- The empty-boundary, rank-one case needed from Schnell, Theorem 1.
The cited statement is over the complex numbers. Transport to other fields
and the existence of the tensor sheaves are separate inputs. -/
def schnellOnModel : Prop :=
  Smooth π → IsProper π → (∃ (r : ℕ) (g : X ⟶ projective (Fin (r+1))),
    IsClosedImmersion (prod.lift π g)) →
  letI := baseField π
  ∀ (d : ℕ) (n m : Fin d → ℕ) (M : X.Modules),
    0 < ∑ i, m i * n i → cotangentFrames π n m M → bigImage k M →
    ∃ D, fixedCanonical π D ∧ ratioDimension π D =
      Module.finrank X.functionField (KaehlerDifferential k X.functionField)

set_option maxHeartbeats 1800000 in
theorem product_general_on_model [Smooth π] [IsProper π] [X.IsSeparated]
    (refs : SchemeReferences) (empty : emptyLogReference π)
    (proj : ∃ (r : ℕ) (g : X ⟶ projective (Fin (r+1))), IsClosedImmersion (prod.lift π g))
    {J : Type} [Finite J] (U : J → X.Opens) (aff : ∀ i, IsAffineOpen (U i)) (cov : iSup U = ⊤)
    (L : X.Modules) (can : fixedCanonical π L) (schnell : schnellOnModel π)
    {d : ℕ} (bundles : ∀ n m : Fin d → ℕ, ∃ M, cotangentFrames π n m M) :
    letI := baseField π
    ∀ F : Fin d → IntermediateField k X.functionField,
    (∀ i, GeneralType k (F i)) → iSup F = ⊤ → GeneralType k X.functionField := by
  letI := baseField π
  intro F gt all
  by_cases alg : Algebra.IsAlgebraic k X.functionField
  · exact Atlas.algebraic_sections.general (function_field_fg π)
  obtain ⟨n,m,x,c,hm,hn,h0,h1,ha⟩ := product_line F gt all
  obtain ⟨M,frames⟩ := bundles n m
  have big := frame_image π refs U aff cov L can n m M frames x c hn h0 h1 ha
  have gen := schnell inferInstance inferInstance proj d n m M
    (positive_word n m x hm ha alg) frames big
  apply valuative_model π U aff cov empty _ gen
  apply Nat.pos_of_ne_zero
  intro zero
  apply alg
  apply trdeg_eq_zero_iff.mp
  rw [function_field_trdeg π,zero,Nat.cast_zero]
end Q473Plus.Effect.Degree
