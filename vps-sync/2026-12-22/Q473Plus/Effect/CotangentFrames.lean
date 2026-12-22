import Q473Plus.Effect.CotangentImage
import Q473Plus.Effect.ValuativeModel
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {k I : Type} [Field k] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of k))

def cotangentFrames (n m : I → ℕ) (M : X.Modules) : Prop :=
  letI := baseField π
  (∀ V : X.Opens, ∀ hv : genericPoint X ∈ V,
    Function.Injective (M.presheaf.germ V (genericPoint X) hv)) ∧
  ∃ e : differentialBlocks k X.functionField n m ≃ₗ[X.functionField] stalkSpace M (genericPoint X),
    ∀ (V : X.Opens) [Nonempty V] (aff : IsAffineOpen V) (hv : genericPoint X ∈ V),
      letI := (baseRing π V).toAlgebra
      letI : IsScalarTower k Γ(X,V) X.functionField := affine_base_tower π
      letI := functionField_isFractionRing_of_isAffineOpen X V aff
      ∀ (r : ℕ) (b : Module.Basis (Fin r) Γ(X,V) (KaehlerDifferential k Γ(X,V))),
      let B := overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b
      Set.range (M.presheaf.germ V (genericPoint X) hv) =
        (Submodule.span (imageRing π V).toSubring
          (Set.range fun p => e (blockBasis n m B p)) : Set (stalkSpace M (genericPoint X)))
end Q473Plus.Effect.Degree
