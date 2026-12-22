import Q473Plus.Effect.SchnellModel
import Q473Plus.Effect.FibreProjections
import Q473Plus.Effect.FibreFG
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
open UniformBombieriLang.BirationalTypes
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] {d : ℕ}

def projectiveTensorModel (k F : Type) [Field k] [Field F] [Algebra k F] (d : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Spec (CommRingCat.of k))
    (_ : Smooth π) (_ : IsProper π) (_ : X.IsSeparated)
    (B : Type) (_ : Finite B) (U : B → X.Opens),
    (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧
    (∃ r : ℕ, ∃ g : X ⟶ projective (Fin (r+1)), IsClosedImmersion (prod.lift π g)) ∧
    (∃ L, fixedCanonical π L) ∧ (∀ n m : Fin d → ℕ, ∃ M, cotangentFrames π n m M) ∧
    letI := baseField π
    Nonempty (X.functionField ≃ₐ[k] F)

theorem coefficient_general [Finite J] (refs : SchemeReferences)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k)), emptyLogReference π)
    (schnell : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k)), schnellOnModel π)
    (model : ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
      ¬ Algebra.IsAlgebraic k F → projectiveTensorModel k F d)
    (a : Fin d → k) (E : Set (MvPolynomial J k))
    (gt : ∀ y : algebraPoints E K, GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin d → K)
    (ho : MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z) (separableOpen k J d) ≠ 0)
    (eq : ∀ F ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z)
      ((universalResidue d F).coeff i.val) = 0) :
    GeneralType k (IntermediateField.adjoin k (Set.range z)) := by
  let W := IntermediateField.adjoin k (Set.range z)
  by_cases alg : Algebra.IsAlgebraic k W
  · exact Atlas.algebraic_sections.general (fibre_fg k z)
  obtain ⟨X,integ,π,sm,pr,sep,B,fin,U,aff,cov,proj,⟨L,can⟩,bundles,⟨iso⟩⟩ :=
    model W (fibre_fg k z) alg
  letI := baseField π
  obtain ⟨F,ht,all⟩ := fibre_projections a E gt z ho eq
  obtain ⟨G,hg,top⟩ := transport_product F ht all iso.symm
  exact Atlas.general_type_equiv iso (product_general_on_model π refs (empty π) proj U aff cov
    L can (schnell π) bundles G hg top)
end Q473Plus.Effect.Degree
