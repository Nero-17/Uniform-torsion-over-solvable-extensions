import Q473Plus.Effect.ProductCurve
import Q473Plus.Effect.AffineSupported
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] [NumberField K]
theorem curve_product_tree (a : Ranked K) {T : Scheme.{0}} [IsIntegral T]
    (t : T ⟶ Spec (CommRingCat.of K)) (u : a.family.X ⟶ T)
    (cart : IsPullback u a.family.π t a.family.t)
    {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t]
    [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) (dimension : topologicalKrullDim T = 1)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = 1)
    (ext : NormalizedExtension) :
    ∃ Z : Set T, IsClosed Z ∧ Z.Finite ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧
      Tree a Z.ncard ∧ Degree.familyBound a.family Z.ncard := by
  obtain ⟨Z,cl,miss,cover⟩ := atlas_nondense_of_citations t g empty solvers citations
    (dim := 1) (by decide) (by simpa using dimension) (by simpa using general) ext
  have proper : Zᶜ.Nonempty := ⟨genericPoint T,miss⟩
  have bd : Degree.familyBound a.family Z.ncard :=
    fun b hb => (product_curve_count t dimension Z cl proper cover a.family u cart b hb).2
  let P := fun _ : Ranked K => True
  have step : realizedStep P ⟨a,trivial⟩ (.terminal Z.ncard) := Or.inr (Or.inr bd)
  have tree : Tree a Z.ncard := Tree.node a (.finite Z.ncard)
    (handles.search (.terminal Z.ncard) step rfl) (fun _ => none) Z.ncard rfl
    (fun _ _ _ eq => by cases eq)
  exact ⟨Z,cl,curve_closed_finite t dimension Z cl proper,miss,cover,tree,tree.sound⟩
#print axioms curve_product_tree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
