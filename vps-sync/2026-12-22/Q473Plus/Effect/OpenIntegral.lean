import Mathlib.AlgebraicGeometry.Geometrically.Integral
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Q473Open
theorem comp_open {U X S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S)
    [IsOpenImmersion i] [GeometricallyIntegral f] [Surjective (i ≫ f)] :
    GeometricallyIntegral (i ≫ f) := by
  constructor
  intro K _ g T a b h
  let j := pullback.lift (a ≫ i) b (by rw [Category.assoc, h.w] : (a ≫ i) ≫ f = b ≫ g)
  have hj : IsPullback j a (pullback.fst f g) i := by
    apply IsPullback.of_right (h₁₂ := pullback.snd f g) _ _ (IsPullback.of_hasPullback f g).flip
    · simpa [j] using h.flip
    · simp [j]
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj.flip inferInstance
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have : Nonempty T := b.surjective.nonempty
  have : AlgebraicGeometry.IsIntegral (pullback f g) :=
    GeometricallyIntegral.geometrically_isIntegral (f := f) _ _ _ (.of_hasPullback _ _)
  exact isIntegral_of_isOpenImmersion j

theorem open_square {U X V S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S)
    (p : U ⟶ V) (v : V ⟶ S) [IsOpenImmersion i] [GeometricallyIntegral f]
    [Surjective p] [IsOpenImmersion v] (w : i ≫ f = p ≫ v) : GeometricallyIntegral p := by
  let j := pullback.lift i p w
  have hj : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ pullback.fst f v) := by simpa [j] using (inferInstance : IsOpenImmersion i)
    exact IsOpenImmersion.of_comp j (pullback.fst f v)
  have he : j ≫ pullback.snd f v = p := by simp [j]
  have hs : Surjective (j ≫ pullback.snd f v) := he.symm ▸ (inferInstance : Surjective p)
  exact he ▸ comp_open j (pullback.snd f v)
end Q473Open
#print axioms Q473Open.open_square
