import Q473Plus.Effect.AtlasException
import Q473Plus.Effect.AffineDimension
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

/-- The degree-zero case of Stacks 02O6 for line bundles, the regularity
statement of 04QM, Lemma 33.25.3, and normality from 04QM, Lemma 33.25.4
and 033L. The dimension comparison is proved internally. -/
structure SchemeCitations : Prop where
  sections : ∀ {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [IsProper π] (M : X.Modules),
    isLineModule M → letI := globalScalars π M
                     FiniteDimensional K Γ(M,⊤)
  regular : ∀ {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (x : X),
    IsRegularLocalRing (X.presheaf.stalk x)
  normal : ∀ {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (V : X.Opens) [Nonempty V],
    IsAffineOpen V → IsIntegrallyClosed Γ(X,V)

theorem scheme_references (citations : SchemeCitations) : SchemeReferences where
  dimension := by
    intro K _ X _ π _ d h
    let _ := baseField π
    obtain ⟨m,hm,t⟩ := function_field_dimension π
    have eq : m = d := by exact_mod_cast hm.symm.trans h
    exact eq ▸ t
  sections := citations.sections
  regular := citations.regular
  normal := citations.normal

variable {K I : Type} [Field K] [NumberField K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

include g in
theorem atlas_nondense_of_citations (empty : emptyLogReference π)
    (solvers : primeSolverReference) (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z :=
  atlas_nondense π g empty solvers (scheme_references citations) hd dimension general ext
end
end Q473Plus.Effect.Payload
