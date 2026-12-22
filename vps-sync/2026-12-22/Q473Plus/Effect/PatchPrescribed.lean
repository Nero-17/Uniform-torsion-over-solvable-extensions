import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.GeneralTypeEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem patch_of_prescribed {K I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X] {q dim : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]
    (refs : SchemeCitations) (D : X.Modules) (can : fixedCanonical π D)
    (solver : Input × ℤ →. Cut) (law : prescribedEmpty (n := q) π D g solver)
    (big : bigLine π D) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim) :
    onEmptyPatch π D g solver := by
  have project : IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) := by rw [Category.id_comp]; infer_instance
  have positive : 0 < topologicalKrullDim X := by rw [dimension]; exact_mod_cast hd
  have contact := empty_cuts (X := X) q K
  have result : onEmptyPatch π D g solver := law inferInstance inferInstance inferInstance project (empty_nc (refs.regular π))
    can.1 big positive contact.1 contact.2
  exact @result
end Q473Plus.Effect.Payload
