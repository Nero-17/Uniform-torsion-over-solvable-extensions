import MarkingGlueNative101
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem marking_glue_iso101 {Y : Scheme} (V : Y.OpenCover)
    (f : ∀ i, (markingCover100 F E).X i ⟶ Y)
    (g : ∀ j, V.X j ⟶ (markingOpen100 F E).toScheme)
    (cf : ∀ i j, pullback.fst ((markingCover100 F E).f i) ((markingCover100 F E).f j) ≫ f i =
      pullback.snd ((markingCover100 F E).f i) ((markingCover100 F E).f j) ≫ f j)
    (cg : ∀ i j, pullback.fst (V.f i) (V.f j) ≫ g i = pullback.snd (V.f i) (V.f j) ≫ g j)
    (left : ∀ i, ∃ j, ∃ a : (markingCover100 F E).X i ⟶ V.X j,
      a ≫ V.f j = f i ∧ a ≫ g j = (markingCover100 F E).f i)
    (right : ∀ j, ∃ i, ∃ b : V.X j ⟶ (markingCover100 F E).X i,
      b ≫ (markingCover100 F E).f i = g j ∧ b ≫ f i = V.f j) :
    ∃ e : (markingOpen100 F E).toScheme ≅ Y,
      (∀ i, (markingCover100 F E).f i ≫ e.hom = f i) ∧ (∀ j, V.f j ≫ e.inv = g j) := by
  obtain ⟨u,hu,_⟩ := marking_glue101 (F := F) (E := E) f cf
  let v := V.glueMorphisms g cg
  have hv : ∀ j, V.f j ≫ v = g j := V.ι_glueMorphisms g cg
  have uv : u ≫ v = 𝟙 _ := by
    apply (markingCover100 F E).hom_ext
    intro i
    obtain ⟨j,a,ha,hb⟩ := left i
    rw [← Category.assoc,hu,← ha,Category.assoc,hv,hb,Category.comp_id]
  have vu : v ≫ u = 𝟙 _ := by
    apply V.hom_ext
    intro j
    obtain ⟨i,b,ha,hb⟩ := right j
    rw [← Category.assoc,hv,← ha,Category.assoc,hu,hb,Category.comp_id]
  exact ⟨⟨u,v,uv,vu⟩,hu,hv⟩

#print axioms marking_glue_iso101
end Q473Plus.Lie.Grid.Model
