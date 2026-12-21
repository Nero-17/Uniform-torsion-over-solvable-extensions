import Legendre473FiniteInverseOpen132
noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem finiteInverseField132 :
    let V := productAtlasOpen473 (false,false)
    ∃ f : V.toScheme ⟶ Spec (.of sumPairRing),
      (f ≫ (chartPairIso false false).inv ≫ pullback.fst (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.fst : pairOpenSource ⟶ fieldTarget).left) ∧
      (f ≫ (chartPairIso false false).inv ≫ pullback.snd (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.snd : pairOpenSource ⟶ fieldTarget).left) ∧
      ∀ (L : Type) [Field L] (u : Spec (.of L) ⟶ V.toScheme),
        ∃ i, ∃ U : V.toScheme.Opens,
        ∃ b : Spec (.of L) ⟶ U.toScheme,
        ∃ a : U.toScheme ⟶ finitePairRefinedOpenCover.X i,
          b ≫ U.ι = u ∧ a ≫ finitePairRefinedOpenCover.f i = U.ι ≫ f ∧
          (b ≫ a) ≫ finitePairRefinedOpenCover.f i = u ≫ f := by
  obtain ⟨f,hl,hr,cover⟩ := finiteInverseOpen132
  refine ⟨f,hl,hr,?_⟩
  intro L inst u
  obtain ⟨i,U,hu,_,a,ha⟩ := cover (u (default : PrimeSpectrum L))
  have h : Set.range u ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    change PrimeSpectrum L at z
    rw [Subsingleton.elim z (default : PrimeSpectrum L)]
    exact ⟨⟨_,hu⟩,rfl⟩
  let b := IsOpenImmersion.lift U.ι u h
  have hb : b ≫ U.ι = u := IsOpenImmersion.lift_fac _ _ _
  refine ⟨i,U,b,a,hb,ha,?_⟩
  rw [Category.assoc, ha, ← Category.assoc, hb]

end Q473.Legendre473
