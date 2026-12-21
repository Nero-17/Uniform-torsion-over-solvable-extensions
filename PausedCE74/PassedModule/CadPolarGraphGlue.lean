import CadPolarGraphTest

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_graph_glue2970 {X Y : Scheme.{0}} (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (forward : ∀ i j, pullback.fst (f i) (V.f j) ≫ U.f i =
      pullback.snd (f i) (V.f j) ≫ g j)
    (backward : ∀ i j, pullback.fst (U.f i) (g j) ≫ f i =
      pullback.snd (U.f i) (g j) ≫ V.f j) :
    ∃! e : X ≅ Y, (∀ i, U.f i ≫ e.hom = f i) ∧ (∀ j, V.f j ≫ e.inv = g j) := by
  have h : ∀ i j {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ V.X j),
      a ≫ f i = b ≫ V.f j ↔ a ≫ U.f i = b ≫ g j := by
    intro i j T a b
    exact polar_graph_test2970 _ _ _ _ (forward i j) (backward i j) a b
  have k : ∀ j i {T : Scheme.{0}} (b : T ⟶ V.X j) (a : T ⟶ U.X i),
      b ≫ g j = a ≫ U.f i ↔ b ≫ V.f j = a ≫ f i := by
    intro j i T b a
    exact ⟨fun e => ((h i j a b).mpr e.symm).symm,
      fun e => ((h i j a b).mp e.symm).symm⟩
  let F := U.glueMorphisms f (polar_graph_overlap2970 U V f g h)
  let G := V.glueMorphisms g (polar_graph_overlap2970 V U g f k)
  have hF (i) : U.f i ≫ F = f i := by simp [F]
  have hG (j) : V.f j ≫ G = g j := by simp [G]
  have fg := polar_graph_inverse2970 U V f g h F G hF hG
  have gf := polar_graph_inverse2970 V U g f k G F hG hF
  refine ⟨⟨F, G, fg, gf⟩, ⟨hF, hG⟩, ?_⟩
  intro e he
  apply Iso.ext
  apply U.hom_ext
  intro i
  exact (he.1 i).trans (hF i).symm

theorem polar_graph_affine2970 {X Y : Scheme.{0}}
    (f : ∀ i, X.affineCover.X i ⟶ Y) (g : ∀ j, Y.affineCover.X j ⟶ X)
    (forward : ∀ i j, pullback.fst (f i) (Y.affineCover.f j) ≫ X.affineCover.f i =
      pullback.snd (f i) (Y.affineCover.f j) ≫ g j)
    (backward : ∀ i j, pullback.fst (X.affineCover.f i) (g j) ≫ f i =
      pullback.snd (X.affineCover.f i) (g j) ≫ Y.affineCover.f j) :
    ∃! e : X ≅ Y, (∀ i, X.affineCover.f i ≫ e.hom = f i) ∧
      (∀ j, Y.affineCover.f j ≫ e.inv = g j) :=
  polar_graph_glue2970 X.affineCover Y.affineCover f g forward backward

end Q473Plus.Cad
