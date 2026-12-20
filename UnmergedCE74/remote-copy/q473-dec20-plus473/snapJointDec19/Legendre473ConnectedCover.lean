import Mathlib

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false in
theorem geometricallyConnected_of_two_charts
    {U V X S : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ X) (f : X ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ p : X, p ∈ Set.range i ∨ p ∈ Set.range j)
    (a : S ⟶ U) (b : S ⟶ V) (hab : a ≫ i = b ≫ j)
    (ha : a ≫ i ≫ f = 𝟙 S)
    [GeometricallyConnected (i ≫ f)] [GeometricallyConnected (j ≫ f)] :
    GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let p := pullback.fst f y
  have chart {W : Scheme.{u}} (k : W ⟶ X) [IsOpenImmersion k]
      [GeometricallyConnected (k ≫ f)] :
      _root_.IsConnected (p ⁻¹' Set.range k) := by
    haveI : ConnectedSpace (pullback k p : Scheme.{u}) :=
      GeometricallyConnected.geometrically_connectedSpace (f := k ≫ f) y _ _
        ((IsPullback.of_hasPullback k p).paste_vert (IsPullback.of_hasPullback f y))
    rw [show p ⁻¹' Set.range k = Set.range (pullback.snd k p) from
      (IsOpenImmersion.range_pullbackSnd k p).symm]
    exact isConnected_range (pullback.snd k p).continuous
  have union_eq : (p ⁻¹' Set.range i) ∪ (p ⁻¹' Set.range j) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ cover (p z)
  rw [connectedSpace_iff_univ, ← union_eq]
  refine _root_.IsConnected.union ?_ (chart i) (chart j)
  let s : Spec (CommRingCat.of K) ⟶ pullback f y :=
    pullback.lift (y ≫ a ≫ i) (𝟙 _) (show (y ≫ a ≫ i) ≫ f = 𝟙 _ ≫ y by
    simp only [Category.assoc, ha, Category.comp_id, Category.id_comp])
  obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  have hs : p (s z) = (y ≫ a ≫ i) z := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun g : Spec (CommRingCat.of K) ⟶ X ↦ g z)
      (pullback.lift_fst _ _ _)
  refine ⟨s z, ⟨a (y z), ?_⟩, ⟨b (y z), ?_⟩⟩
  · exact hs.symm
  · rw [hab] at hs
    exact hs.symm

end Q473.Legendre473
