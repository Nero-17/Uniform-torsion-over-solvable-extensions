import CadPolarFrameIso

open CategoryTheory
namespace Q473Plus.Cad

theorem polar_iso_descent2970 {C D : Type*} [Category C] [Category D]
    (L : C ⥤ D) [L.Faithful] {X Y : C}
    (P T : D ⥤ Type*) (p : P.obj (L.obj X)) (q : P.obj (L.obj Y))
    {V : Type*} (a : V ≃ T.obj (L.obj X)) (b : V ≃ T.obj (L.obj Y))
    (rigid : ∀ h : L.obj Y ≅ L.obj Y, P.map h.hom q = q →
      (∀ y, T.map h.hom y = y) → h = Iso.refl (L.obj Y))
    (f : L.obj X ≅ L.obj Y) (fp : P.map f.hom p = q)
    (ft : ∀ i, T.map f.hom (a i) = b i)
    {G : Type*} [Group G] [MulAction G (L.obj X ≅ L.obj Y)]
    (gp : ∀ σ : G, P.map (σ • f).hom p = q)
    (gt : ∀ σ : G, ∀ i, T.map (σ • f).hom (a i) = b i)
    (forward : (∀ σ : G, (σ • f).hom = f.hom) → ∃ u : X ⟶ Y, L.map u = f.hom)
    (backward : (∀ σ : G, (σ • f).inv = f.inv) → ∃ v : Y ⟶ X, L.map v = f.inv) :
    ∃! e : X ≅ Y, L.mapIso e = f := by
  obtain ⟨_, fixed, mapped⟩ := polar_frame_iso_fixed2970 P T p q a b rigid f fp ft gp gt
  specialize mapped (𝟭 D)
  obtain ⟨u, hu⟩ := forward (fun σ => congrArg Iso.hom (fixed σ))
  obtain ⟨v, hv⟩ := backward (fun σ => congrArg Iso.inv (fixed σ))
  have uv : u ≫ v = 𝟙 X := by
    apply L.map_injective
    rw [L.map_comp, hu, hv, f.hom_inv_id, L.map_id]
  have vu : v ≫ u = 𝟙 Y := by
    apply L.map_injective
    rw [L.map_comp, hv, hu, f.inv_hom_id, L.map_id]
  refine ⟨⟨u, v, uv, vu⟩, Iso.ext hu, ?_⟩
  intro e he
  apply Iso.ext
  apply L.map_injective
  exact (congrArg Iso.hom he).trans hu.symm

end Q473Plus.Cad
