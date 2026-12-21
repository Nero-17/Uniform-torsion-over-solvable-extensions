import CadPolarGraphGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_graph_reflect2970 {D : Type*} [Category D]
    (B : Scheme.{0} ⥤ D) [B.Faithful]
    {X Y : Scheme.{0}} (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (e : B.obj X ≅ B.obj Y)
    (hf : ∀ i, B.map (f i) = B.map (U.f i) ≫ e.hom)
    (hg : ∀ j, B.map (g j) = B.map (V.f j) ≫ e.inv) :
    ∃! q : X ≅ Y, (∀ i, U.f i ≫ q.hom = f i) ∧
      (∀ j, V.f j ≫ q.inv = g j) := by
  apply polar_graph_glue2970 U V f g
  · intro i j
    have h := congrArg (fun t => B.map t)
      (pullback.condition (f := f i) (g := V.f j))
    rw [B.map_comp, B.map_comp, hf] at h
    apply B.map_injective
    rw [B.map_comp, B.map_comp, hg, ← Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro i j
    have h := congrArg (fun t => B.map t)
      (pullback.condition (f := U.f i) (g := g j))
    rw [B.map_comp, B.map_comp, hg] at h
    apply B.map_injective
    rw [B.map_comp, B.map_comp, hf, ← Category.assoc, h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Q473Plus.Cad
