import Legendre473RefinedFourSchemeCover
import Legendre473ChartPairPullback
import Legendre473ProductFieldAtlas
noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem finiteProductAffineFour97 :
    let V := productAtlasOpen473 (false,false)
    ∃ f : V.toScheme ⟶ Spec (.of sumPairRing),
      (f ≫ (chartPairIso false false).inv ≫ pullback.fst (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.fst : pairOpenSource ⟶ fieldTarget).left) ∧
      (f ≫ (chartPairIso false false).inv ≫ pullback.snd (chartPairBase false) (chartPairBase false) ≫ legendreIn false =
        V.ι ≫ (prod.snd : pairOpenSource ⟶ fieldTarget).left) ∧
      ∀ x : V.toScheme, ∃ i, f x ∈ Set.range (finitePairRefinedOpenCover.f i) := by
  let V := productAtlasOpen473 (false,false)
  let l := V.ι ≫ (prod.fst : pairOpenSource ⟶ fieldTarget).left
  let r := V.ι ≫ (prod.snd : pairOpenSource ⟶ fieldTarget).left
  have hl : Set.range l ⊆ Set.range (legendreIn false) := by
    rintro _ ⟨x,rfl⟩
    exact x.property.1
  have hr : Set.range r ⊆ Set.range (legendreIn false) := by
    rintro _ ⟨x,rfl⟩
    exact x.property.2
  let a := IsOpenImmersion.lift (legendreIn false) l hl
  let b := IsOpenImmersion.lift (legendreIn false) r hr
  have ha : a ≫ legendreIn false = l := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ legendreIn false = r := IsOpenImmersion.lift_fac _ _ _
  have h : a ≫ chartPairBase false = b ≫ chartPairBase false := by
    change a ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart false))) = _
    unfold chartPairBase
    rw [← legendreIn_toBase, ← Category.assoc, ← Category.assoc, ha, hb]
    unfold l r
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun z : pairOpenSource.left ⟶ Spec (.of ℚ) => V.ι ≫ z)
      ((Over.w (prod.fst : pairOpenSource ⟶ fieldTarget)).trans
        (Over.w (prod.snd : pairOpenSource ⟶ fieldTarget)).symm)
  let t := pullback.lift a b h
  refine ⟨t ≫ (chartPairIso false false).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    unfold t
    rw [pullback.lift_fst_assoc, ha]
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    unfold t
    rw [pullback.lift_snd_assoc, hb]
  · intro x
    obtain ⟨i,y,hy⟩ := finitePairRefinedOpenCover.exists_eq ((t ≫ (chartPairIso false false).hom) x)
    exact ⟨i,y,hy⟩

end Q473.Legendre473
