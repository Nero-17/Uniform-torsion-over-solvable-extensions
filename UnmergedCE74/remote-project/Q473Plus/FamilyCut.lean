import Q473Plus.ResidueCut
import Q473Plus.ProjectedImages
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {E k : Type} [Field E] [Field k]
noncomputable def family_points (A : AbelianVariety E)
    (j : E →+* k) (e : AlgebraicClosure E ≃+* k)
    (comm : ∀ r, e (algebraMap E (AlgebraicClosure E) r) = j r) :
    A.Points ≃ {z : Spec (CommRingCat.of k) ⟶ A.obj.left //
      z ≫ A.obj.hom = Spec.map (CommRingCat.ofHom j)} := by
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  let b := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have ab : a ≫ b = 𝟙 _ := by
    unfold a b
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply))
  have ba : b ≫ a = 𝟙 _ := by
    unfold a b
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply))
  have ac : a ≫ (geometricSpec E).hom = Spec.map (CommRingCat.ofHom j) := by
    change a ≫ Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) = _
    unfold a
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext comm))
  refine ⟨fun z => ⟨a ≫ z.left,?_⟩, fun z => Over.homMk (b ≫ z.val) ?_,?_,?_⟩
  · erw [Category.assoc,Over.w,ac]
  · erw [Category.assoc,z.property,← ac,← Category.assoc,ba,Category.id_comp]
  · intro z
    apply Over.OverMorphism.ext
    change b ≫ a ≫ z.left = z.left
    erw [← Category.assoc,ba,Category.id_comp]
  · intro z
    apply Subtype.ext
    change a ≫ b ≫ z.val = z.val
    erw [← Category.assoc,ab,Category.id_comp]

noncomputable def family_cut (A : AbelianVariety E)
    (j : E →+* k) (e : AlgebraicClosure E ≃+* k)
    (comm : ∀ r, e (algebraMap E (AlgebraicClosure E) r) = j r)
    {S V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x) :
    A.Points ≃ {z : Spec (CommRingCat.of k) ⟶ V //
      z ≫ t = Spec.map (CommRingCat.ofHom j) ≫ x} :=
  (family_points A j e comm).trans (residue_points j x t f A.obj.hom h)
end Q473Plus
namespace Q473Plus
variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]
variable (A : AbelianVariety E) {S V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x)
local notation "L" => AlgebraicClosure K
include h in
noncomputable def canonical_family_cut (K : Type) [Field K] [NumberField K] [Algebra E K] :
    A.Points ≃ {z : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ V //
      z ≫ t = Spec.map (CommRingCat.ofHom ((algebraMap K (AlgebraicClosure K)).comp
        (algebraMap E K))) ≫ x} := by
  let e := (residueEmbeddingPair E K).val.2
  refine family_cut A _ e.symm ?_ x t f h
  intro r
  apply e.injective
  rw [e.apply_symm_apply]
  exact (((residueEmbeddingPair E K).property (algebraMap E K r)).trans
    ((residueEmbeddingPair E K).val.1.commutes r)).symm

theorem canonical_family_cut_smul (s : Field.absoluteGaloisGroup K) (z : A.Points) :
    (canonical_family_cut A x t f h K
      ((show Field.absoluteGaloisGroup E from residueRestriction E K s) • z)).val =
    Spec.map (CommRingCat.ofHom (show L ≃ₐ[K] L from s).toRingEquiv.toRingHom) ≫
      (canonical_family_cut A x t f h K z).val := by
  let e := (residueEmbeddingPair E K).val.2
  let τ := residueRestriction E K s
  let a := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let g := Spec.map (CommRingCat.ofHom (show L ≃ₐ[K] L from s).toRingEquiv.toRingHom)
  have comm : a ≫ Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) = g ≫ a := by
    unfold a g
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact e.symm_apply_apply ((show L ≃ₐ[K] L from s) (e.symm r))
  change (a ≫ Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫
    (show geometricSpec E ⟶ A.obj from z).left) ≫ f =
    g ≫ (a ≫ (show geometricSpec E ⟶ A.obj from z).left) ≫ f
  erw [← Category.assoc a,comm,Category.assoc,Category.assoc]
end Q473Plus
