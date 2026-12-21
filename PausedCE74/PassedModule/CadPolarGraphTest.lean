import CadPolarAffineGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_graph_test2970 {A B X Y : Scheme.{0}}
    (u : A ⟶ X) (v : B ⟶ Y) (f : A ⟶ Y) (g : B ⟶ X)
    (forward : pullback.fst f v ≫ u = pullback.snd f v ≫ g)
    (backward : pullback.fst u g ≫ f = pullback.snd u g ≫ v)
    {T : Scheme.{0}} (a : T ⟶ A) (b : T ⟶ B) :
    a ≫ f = b ≫ v ↔ a ≫ u = b ≫ g := by
  constructor
  · intro h
    have H := congrArg (fun q : pullback f v ⟶ X => pullback.lift a b h ≫ q) forward
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using H
  · intro h
    have H := congrArg (fun q : pullback u g ⟶ Y => pullback.lift a b h ≫ q) backward
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using H

theorem polar_graph_overlap2970 {X Y : Scheme.{0}} (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (h : ∀ i j {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ V.X j),
      a ≫ f i = b ≫ V.f j ↔ a ≫ U.f i = b ≫ g j) :
    ∀ i k, pullback.fst (U.f i) (U.f k) ≫ f i =
      pullback.snd (U.f i) (U.f k) ≫ f k := by
  intro i k
  let a := pullback.fst (U.f i) (U.f k)
  let c := pullback.snd (U.f i) (U.f k)
  have hac : a ≫ U.f i = c ≫ U.f k := pullback.condition
  apply (V.pullback₁ (a ≫ f i)).hom_ext
  intro j
  let p := pullback.fst (a ≫ f i) (V.f j)
  let q := pullback.snd (a ≫ f i) (V.f j)
  have hp : p ≫ (a ≫ f i) = q ≫ V.f j := pullback.condition
  have ha : (p ≫ a) ≫ U.f i = q ≫ g j :=
    (h i j (p ≫ a) q).mp (by rw [Category.assoc]; exact hp)
  have hc : (p ≫ c) ≫ U.f k = q ≫ g j := by
    rw [Category.assoc, ← hac, ← Category.assoc]
    exact ha
  change p ≫ (a ≫ f i) = p ≫ (c ≫ f k)
  rw [hp, ← Category.assoc]
  exact ((h k j (p ≫ c) q).mpr hc).symm

theorem polar_graph_inverse2970 {X Y : Scheme.{0}} (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (h : ∀ i j {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ V.X j),
      a ≫ f i = b ≫ V.f j ↔ a ≫ U.f i = b ≫ g j)
    (F : X ⟶ Y) (G : Y ⟶ X)
    (hf : ∀ i, U.f i ≫ F = f i) (hg : ∀ j, V.f j ≫ G = g j) :
    F ≫ G = 𝟙 X := by
  apply U.hom_ext
  intro i
  rw [← Category.assoc, hf, Category.comp_id]
  apply (V.pullback₁ (f i)).hom_ext
  intro j
  let p := pullback.fst (f i) (V.f j)
  let q := pullback.snd (f i) (V.f j)
  have hp : p ≫ f i = q ≫ V.f j := pullback.condition
  change p ≫ (f i ≫ G) = p ≫ U.f i
  rw [← Category.assoc, hp, Category.assoc]
  exact (congrArg (fun t : V.X j ⟶ X => q ≫ t) (hg j)).trans ((h i j p q).mp hp).symm

end Q473Plus.Cad
