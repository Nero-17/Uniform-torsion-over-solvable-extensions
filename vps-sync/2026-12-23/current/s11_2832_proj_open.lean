import Mathlib

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace Q473.ProjOpen2832
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ V)

def intoOpen : X ⟶ V.toScheme :=
  X.topIso.inv ≫ f.resLE V ⊤ h

@[reassoc (attr := simp)]
lemma intoOpen_fac : intoOpen f V h ≫ V.ι = f := by
  rw [intoOpen, Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]

variable [QuasiCompact f]

lemma kernel :
    (intoOpen f V h).imageι.ker = (f.imageι ∣_ V).ker := by
  haveI : IsIso (f ⁻¹ᵁ V).ι := by
    rw [top_unique h]
    change IsIso X.topIso.hom
    infer_instance
  have E : (f ⁻¹ᵁ V).ι ≫ intoOpen f V h = f ∣_ V := by
    rw [← cancel_mono V.ι, Category.assoc, intoOpen_fac, morphismRestrict_ι]
  have A : (intoOpen f V h).imageι.ker = (intoOpen f V h).ker :=
    Scheme.IdealSheafData.ker_subschemeι _
  have B : f.imageι.ker = f.ker := Scheme.IdealSheafData.ker_subschemeι _
  rw [A, ← Scheme.Hom.ker_comp_of_isIso (f ⁻¹ᵁ V).ι (intoOpen f V h), E]
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.ker_morphismRestrict_ideal, Scheme.ker_morphismRestrict_ideal, B]

def imageIso : (intoOpen f V h).image ≅ (f.imageι ⁻¹ᵁ V).toScheme where
  hom := IsClosedImmersion.lift (f.imageι ∣_ V) (intoOpen f V h).imageι (kernel f V h).ge
  inv := IsClosedImmersion.lift (intoOpen f V h).imageι (f.imageι ∣_ V) (kernel f V h).le
  hom_inv_id := by
    rw [← cancel_mono (intoOpen f V h).imageι, Category.assoc,
      IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (f.imageι ∣_ V), Category.assoc,
      IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]

@[reassoc]
lemma imageIso_fac :
    (imageIso f V h).hom ≫ (f.imageι ∣_ V) = (intoOpen f V h).imageι :=
  IsClosedImmersion.lift_fac _ _ _

lemma toImage_fac :
    (intoOpen f V h).toImage ≫ (imageIso f V h).hom ≫ (f.imageι ⁻¹ᵁ V).ι = f.toImage := by
  rw [← cancel_mono f.imageι, Category.assoc, Category.assoc,
    ← morphismRestrict_ι, imageIso_fac_assoc, Scheme.Hom.toImage_imageι_assoc,
    intoOpen_fac, Scheme.Hom.toImage_imageι]

include h in
lemma dense_open [Nonempty X] :
    (f.imageι ⁻¹ᵁ V : Set f.image).Nonempty ∧ Dense (f.imageι ⁻¹ᵁ V : Set f.image) := by
  have sub : Set.range f.toImage ⊆ (f.imageι ⁻¹ᵁ V : Set f.image) := by
    rintro _ ⟨x, rfl⟩
    change f.imageι (f.toImage x) ∈ V
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    exact h (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨(Set.range_nonempty f.toImage).mono sub, Dense.mono sub f.toImage.denseRange⟩

end Q473.ProjOpen2832
