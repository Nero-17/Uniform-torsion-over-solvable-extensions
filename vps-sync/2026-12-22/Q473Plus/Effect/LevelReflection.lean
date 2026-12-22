import Q473Plus.Effect.ProjectiveReflection
import Q473Plus.Effect.SymplecticGenerators
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
open Q473.DepthBridge.GeometricDescent
namespace Q473Plus.Effect.Atlas.Query
open RankTables Q473.Main
variable {K : Type} [Field K] [NumberField K] {X : AbelianVariety K} (Z : BinaryProduct X X)
theorem projective_level_reflection {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left)
    (a b : (cover Z.variety.obj).left ⟶ P) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ π = (scalar Z.variety.obj).left) (hb : b ≫ π = (scalar Z.variety.obj).left)
    (same : Set.range (geometricMark Z.variety a) = Set.range (geometricMark Z.variety b))
    (law : ((geometricSpec K).left ⟶ P) → ((geometricSpec K).left ⟶ P) →
      ((geometricSpec K).left ⟶ P) → Prop)
    (src : ∀ x y z, law (geometricMark Z.variety a x) (geometricMark Z.variety a y) (geometricMark Z.variety a z) ↔ x+y=z)
    (dst : ∀ x y z, law (geometricMark Z.variety b x) (geometricMark Z.variety b y) (geometricMark Z.variety b z) ↔ x+y=z) 
    {E D : Type} [Ring E] [StarRing E] [AddCommGroup D]
    (analytic : GeometricUniformisation) (identify : E ≃+* ↥(geometricEndRing Z.variety))
    (μ : Z.variety.Points →+ D) (dual : ↥(geometricEndRing Z.variety) → D →+ D)
    (adj : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (B C : E) {N : ℕ} (hn : 0 < N)
    (hyperplane : (Z.variety.Points → ((geometricSpec K).left ⟶ P)) → Z.variety.Points → D)
    (pull : ∀ u : (↥(geometricEndRing Z.variety))ˣ, ∀ x,
       hyperplane (geometricMark Z.variety b ∘ u.val.val) x =
         dual u.val (hyperplane (geometricMark Z.variety b) (u.val.val x)))
    (ba : ∀ x, hyperplane (geometricMark Z.variety a) x = (2*N) • μ ((identify B).val x))
    (bc : ∀ x, hyperplane (geometricMark Z.variety b) x = (2*N) • μ ((identify C).val x))

    (β δ : SymplecticCoordinates Z.variety.dim N ≃+
        ↥(division X.Points N) × ↥(division X.Points N))
    (slots : ∀ j, geometricMark Z.variety a ((divisionPair Z.points N).symm (β (symplecticMark N j))).val =
      geometricMark Z.variety b ((divisionPair Z.points N).symm (δ (symplecticMark N j))).val) :
    ∃ u : (↥(geometricEndRing Z.variety))ˣ,
      (∀ x, μ ((identify B).val x) = dual u.val (μ ((identify C).val (u.val.val x)))) ∧
      ∀ w, u.val.val ((divisionPair Z.points N).symm (β w)).val =
        ((divisionPair Z.points N).symm (δ w)).val := by
  let : NeZero N := ⟨hn.ne'⟩
  let α := (division Z.variety.Points N).subtype.comp (divisionPair Z.points N).symm.toAddMonoidHom
  apply projective_marked_reflection Z.variety π a b ha hb same law src dst analytic identify μ dual adj
    B C hn hyperplane pull ba bc (α.comp β.toAddMonoidHom) (α.comp δ.toAddMonoidHom)
    _ (symplecticMark_span Z.variety.dim N)
  rintro _ ⟨j,rfl⟩
  exact slots j
end Q473Plus.Effect.Atlas.Query
