import Q473Plus.Effect.LevelReflection
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
open Q473.DepthBridge.GeometricDescent
namespace Q473Plus.Effect.Atlas.Query
open RankTables Q473.Main
variable {K : Type} [Field K] [NumberField K] {X : AbelianVariety K} (Z : BinaryProduct X X)
theorem classified_reflection {T Y : Type} (classify : T → Y)
    {E D : Type} [Ring E] [StarRing E] [AddCommGroup D]
    (analytic : GeometricUniformisation) (identify : E ≃+* ↥(geometricEndRing Z.variety))
    (μ : Z.variety.Points →+ D) (dual : ↥(geometricEndRing Z.variety) → D →+ D)
    (adj : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (B : T → E) {N : ℕ} (hn : 0 < N)
    (β : T → SymplecticCoordinates Z.variety.dim N ≃+
        ↥(division X.Points N) × ↥(division X.Points N))
    {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left)
    (a : T → ((cover Z.variety.obj).left ⟶ P)) [∀ t, IsClosedImmersion (a t)]
    (ha : ∀ t, a t ≫ π = (scalar Z.variety.obj).left)
    (image : Y → Set ((geometricSpec K).left ⟶ P))
    (range_eq : ∀ t, Set.range (geometricMark Z.variety (a t)) = image (classify t))
    (law : Y → ((geometricSpec K).left ⟶ P) → ((geometricSpec K).left ⟶ P) →
      ((geometricSpec K).left ⟶ P) → Prop)
    (src : ∀ t x y z, law (classify t) (geometricMark Z.variety (a t) x)
      (geometricMark Z.variety (a t) y) (geometricMark Z.variety (a t) z) ↔ x+y=z)
    (hyperplane : (Z.variety.Points → ((geometricSpec K).left ⟶ P)) → Z.variety.Points → D)
    (pull : ∀ t (u : (↥(geometricEndRing Z.variety))ˣ) x,
       hyperplane (geometricMark Z.variety (a t) ∘ u.val.val) x =
         dual u.val (hyperplane (geometricMark Z.variety (a t)) (u.val.val x)))
    (ba : ∀ t x, hyperplane (geometricMark Z.variety (a t)) x = (2*N) • μ ((identify (B t)).val x))
    (slot : Y → (Fin Z.variety.dim ⊕ Fin Z.variety.dim) → ((geometricSpec K).left ⟶ P))
    (mark : ∀ t j, geometricMark Z.variety (a t)
        ((divisionPair Z.points N).symm (β t (symplecticMark N j))).val = slot (classify t) j) :
    ∀ y z : T, classify y = classify z →
    ∃ u : (↥(geometricEndRing Z.variety))ˣ,
      (∀ x, μ ((identify (B y)).val x) = dual u.val (μ ((identify (B z)).val (u.val.val x)))) ∧
      ∀ w, u.val.val ((divisionPair Z.points N).symm (β y w)).val =
        ((divisionPair Z.points N).symm (β z w)).val := by
  intro y z h
  refine projective_level_reflection Z π (a y) (a z) (ha y) (ha z) ?_ (law (classify y))
    (src y) ?_ analytic identify μ dual adj (B y) (B z) hn hyperplane (pull z)
    (ba y) (ba z) (β y) (β z) ?_
  · rw [range_eq, range_eq, h]
  · rw [h]
    exact src z
  · intro j
    rw [mark, mark, h]
end Q473Plus.Effect.Atlas.Query
