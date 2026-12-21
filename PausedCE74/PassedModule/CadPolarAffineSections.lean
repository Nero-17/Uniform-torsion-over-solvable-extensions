import CadPolarGraphGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_affine_graph_sections2970 {X Y : Scheme.{0}}
    (f : ∀ i, X.affineCover.X i ⟶ Y) (g : ∀ j, Y.affineCover.X j ⟶ X)
    (sections : ∀ i j (T : Scheme.{0}) k
      (a : T.affineCover.X k ⟶ X.affineCover.X i)
      (b : T.affineCover.X k ⟶ Y.affineCover.X j),
      a ≫ f i = b ≫ Y.affineCover.f j ↔ a ≫ X.affineCover.f i = b ≫ g j) :
    ∃! e : X ≅ Y, (∀ i, X.affineCover.f i ≫ e.hom = f i) ∧
      (∀ j, Y.affineCover.f j ≫ e.inv = g j) := by
  apply polar_graph_affine2970 f g
  · intro i j
    let T := pullback (f i) (Y.affineCover.f j)
    apply T.affineCover.hom_ext
    intro k
    let a := pullback.fst (f i) (Y.affineCover.f j)
    let b := pullback.snd (f i) (Y.affineCover.f j)
    have h : a ≫ f i = b ≫ Y.affineCover.f j := pullback.condition
    simpa only [Category.assoc] using
      (sections i j T k (T.affineCover.f k ≫ a) (T.affineCover.f k ≫ b)).mp
        (by simp only [Category.assoc, h])
  · intro i j
    let T := pullback (X.affineCover.f i) (g j)
    apply T.affineCover.hom_ext
    intro k
    let a := pullback.fst (X.affineCover.f i) (g j)
    let b := pullback.snd (X.affineCover.f i) (g j)
    have h : a ≫ X.affineCover.f i = b ≫ g j := pullback.condition
    simpa only [Category.assoc] using
      (sections i j T k (T.affineCover.f k ≫ a) (T.affineCover.f k ≫ b)).mpr
        (by simp only [Category.assoc, h])

end Q473Plus.Cad

