import Legendre473AffineFourPull97
noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem finiteInverseOpen132 :
    let V := productAtlasOpen473 (false,false)
    ∃ f : V.toScheme ⟶ Spec (.of sumPairRing),
      (f ≫ (chartPairIso false false).inv ≫ pullback.fst (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.fst : pairOpenSource ⟶ fieldTarget).left) ∧
      (f ≫ (chartPairIso false false).inv ≫ pullback.snd (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.snd : pairOpenSource ⟶ fieldTarget).left) ∧
      ∀ x : V.toScheme, ∃ i, ∃ U : V.toScheme.Opens, x ∈ U ∧
        (∀ z : V.toScheme, z ∈ U ↔ f z ∈ Set.range (finitePairRefinedOpenCover.f i)) ∧
        ∃ a : U.toScheme ⟶ finitePairRefinedOpenCover.X i,
          a ≫ finitePairRefinedOpenCover.f i = U.ι ≫ f := by
  obtain ⟨f,hl,hr,cover⟩ := finiteProductAffineFour97
  refine ⟨f,hl,hr,?_⟩
  intro x
  obtain ⟨i,hi⟩ := cover x
  let U := f ⁻¹ᵁ (finitePairRefinedOpenCover.f i).opensRange
  have h : Set.range (U.ι ≫ f) ⊆ Set.range (finitePairRefinedOpenCover.f i) := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  exact ⟨i,U,hi,fun _ => Iff.rfl,IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac _ _ h⟩

end Q473.Legendre473
