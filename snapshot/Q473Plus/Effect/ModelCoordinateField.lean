import Q473Plus.Effect.ValuativeModel
import Q473Plus.Effect.AlgebraicSections
namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory UniformBombieriLang.BirationalTypes Q473Plus.Effect.Payload
variable {k K Ω : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

def canonicalModel (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Spec (CommRingCat.of k))
    (_ : Smooth π) (_ : IsProper π) (_ : X.IsSeparated)
    (J : Type) (_ : Finite J) (U : J → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧
    emptyLogReference π ∧
    letI := baseField π
    let n := Module.finrank X.functionField (KaehlerDifferential k X.functionField)
    Nonempty (X.functionField ≃ₐ[k] F) ∧ 0 < n ∧ ∃ D, fixedCanonical π D ∧ ratioDimension π D = n

theorem model_coordinate_field {n : ℕ} (y : Fin n → Ω)
    (h : ¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range y)) →
      canonicalModel k (IntermediateField.adjoin k (Set.range y)))
    (f : K →ₐ[k] Ω) (W : IntermediateField k K)
    (eq : W.map f = IntermediateField.adjoin k (Set.range y)) :
    GeneralType k W := by
  by_cases alg : Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range y))
  · exact projective_coordinate_field y algebraic_sections f W eq
  obtain ⟨X,integ,π,sm,pr,sep,J,fin,U,av,cov,empty,⟨e⟩,hn,gen⟩ := h alg
  letI := baseField π
  exact general_type_equiv (e.trans ((W.equivMap f).trans (IntermediateField.equivOfEq eq)).symm)
    (valuative_model π U av cov empty hn gen)
end Q473Plus.Effect.Atlas
