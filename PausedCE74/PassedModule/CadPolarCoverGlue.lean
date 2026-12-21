import Q473Plus.GeometricMarkings

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_cover_glue2970 {X Y : Scheme.{0}}
    (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (hf : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j)
    (hg : ∀ i j, pullback.fst (V.f i) (V.f j) ≫ g i =
      pullback.snd (V.f i) (V.f j) ≫ g j)
    (left : ∀ i, ∃ j, ∃ a : U.X i ⟶ V.X j, f i = a ≫ V.f j ∧ a ≫ g j = U.f i)
    (right : ∀ j, ∃ i, ∃ a : V.X j ⟶ U.X i, g j = a ≫ U.f i ∧ a ≫ f i = V.f j) :
    ∃! e : X ≅ Y, ∀ i, U.f i ≫ e.hom = f i := by
  let F := U.glueMorphisms f hf
  let G := V.glueMorphisms g hg
  have hF (i) : U.f i ≫ F = f i := by simp [F]
  have hG (j) : V.f j ≫ G = g j := by simp [G]
  have fg : F ≫ G = 𝟙 X := by
    apply U.hom_ext
    intro i
    obtain ⟨j, a, ha, hb⟩ := left i
    rw [← Category.assoc, hF, ha, Category.assoc, hG, hb, Category.comp_id]
  have gf : G ≫ F = 𝟙 Y := by
    apply V.hom_ext
    intro j
    obtain ⟨i, a, ha, hb⟩ := right j
    rw [← Category.assoc, hG, ha, Category.assoc, hF, hb, Category.comp_id]
  refine ⟨⟨F, G, fg, gf⟩, hF, ?_⟩
  intro e he
  apply Iso.ext
  apply U.hom_ext
  intro i
  exact (he i).trans (hF i).symm

end Q473Plus.Cad
