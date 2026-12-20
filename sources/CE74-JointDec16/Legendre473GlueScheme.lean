import Legendre473GlueIso

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def glueLeft : Spec (CommRingCat.of (Overlap false)) ⟶ Spec (CommRingCat.of (Chart false)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Chart false) (Overlap false)))

def glueRight : Spec (CommRingCat.of (Overlap false)) ⟶ Spec (CommRingCat.of (Chart true)) :=
  Spec.map (overlapEquiv false).toRingEquiv.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (Chart true) (Overlap true)))

instance : IsOpenImmersion glueLeft := by
  unfold glueLeft
  infer_instance

instance : IsOpenImmersion glueRight := by
  unfold glueRight
  infer_instance

def legendreScheme : Scheme.{0} := pushout glueLeft glueRight

def legendreInl : Spec (CommRingCat.of (Chart false)) ⟶ legendreScheme :=
  pushout.inl glueLeft glueRight

def legendreInr : Spec (CommRingCat.of (Chart true)) ⟶ legendreScheme :=
  pushout.inr glueLeft glueRight

instance : IsOpenImmersion legendreInl :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span glueLeft glueRight) WalkingSpan.left))

instance : IsOpenImmersion legendreInr :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span glueLeft glueRight) WalkingSpan.right))

@[reassoc]
theorem legendre_glue : glueLeft ≫ legendreInl = glueRight ≫ legendreInr :=
  pushout.condition

private theorem overlap_base (b : Bool) :
    Spec.map (CommRingCat.ofHom (algebraMap (Chart b) (Overlap b))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Overlap b))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq ℚ (Chart b) (Overlap b)]

theorem legendre_base_compat :
    glueLeft ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart false))) =
    glueRight ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart true))) := by
  rw [glueLeft, glueRight, Category.assoc, overlap_base, overlap_base, ← Spec.map_comp]
  apply congrArg Spec.map
  ext q
  exact ((overlapEquiv false).commutes q).symm

def legendreToBase : legendreScheme ⟶ Spec (CommRingCat.of ℚ) :=
  pushout.desc _ _ legendre_base_compat

@[reassoc (attr := simp)]
theorem legendreInl_toBase : legendreInl ≫ legendreToBase =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart false))) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem legendreInr_toBase : legendreInr ≫ legendreToBase =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart true))) :=
  pushout.inr_desc _ _ _

theorem legendre_jointly_surjective (p : legendreScheme) :
    p ∈ Set.range legendreInl ∨ p ∈ Set.range legendreInr := by
  obtain ⟨i, z, hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span glueLeft glueRight) p
  obtain (⟨⟩ | ⟨⟨⟩⟩) := i
  · left
    refine ⟨glueLeft z, ?_⟩
    have h := colimit.w (span glueLeft glueRight) WalkingSpan.Hom.fst
    rw [← Scheme.Hom.comp_apply]
    change ((span glueLeft glueRight).map WalkingSpan.Hom.fst ≫
      colimit.ι (span glueLeft glueRight) WalkingSpan.left) z = _
    rw [h]
    exact hz
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr ⟨z, hz⟩

def legendreIn : ∀ b : Bool, Spec (CommRingCat.of (Chart b)) ⟶ legendreScheme
  | false => legendreInl
  | true => legendreInr

instance (b : Bool) : IsOpenImmersion (legendreIn b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion legendreInl)
  · exact inferInstanceAs (IsOpenImmersion legendreInr)

def legendreCover : legendreScheme.OpenCover where
  I₀ := Bool
  X b := Spec (CommRingCat.of (Chart b))
  f := legendreIn
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p => ?_, fun b => inferInstanceAs (IsOpenImmersion (legendreIn b))⟩
    rcases legendre_jointly_surjective p with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

@[reassoc (attr := simp)]
theorem legendreIn_toBase (b : Bool) : legendreIn b ≫ legendreToBase =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))) := by
  cases b
  · exact legendreInl_toBase
  · exact legendreInr_toBase

end Q473.Legendre473
