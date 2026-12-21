import Q473Plus.GeometricMarkings

open CategoryTheory
namespace Q473Plus.Cad

universe u v w z

theorem polar_frame_iso_fixed2970 {C : Type u} [Category.{v} C] {X Y : C}
    (P : C ⥤ Type w) (T : C ⥤ Type z)
    (p : P.obj X) (q : P.obj Y)
    {V : Type*} (a : V ≃ T.obj X) (b : V ≃ T.obj Y)
    (rigid : ∀ h : Y ≅ Y, P.map h.hom q = q →
      (∀ y, T.map h.hom y = y) → h = Iso.refl Y)
    (f : X ≅ Y) (fp : P.map f.hom p = q)
    (ft : ∀ i, T.map f.hom (a i) = b i)
    {G : Type*} [Group G] [MulAction G (X ≅ Y)]
    (gp : ∀ σ : G, P.map (σ • f).hom p = q)
    (gt : ∀ σ : G, ∀ i, T.map (σ • f).hom (a i) = b i) :
    (∃! g : X ≅ Y, P.map g.hom p = q ∧ ∀ i, T.map g.hom (a i) = b i) ∧
    (∀ σ : G, σ • f = f) ∧
    (∀ {D : Type*} [Category D] (L : C ⥤ D) (σ : G),
      L.mapIso (σ • f) = L.mapIso f) := by
  have unique (g : X ≅ Y) (hg : P.map g.hom p = q ∧
      ∀ i, T.map g.hom (a i) = b i) : g = f := by
    have e : f.symm ≪≫ g = Iso.refl Y := by
      apply rigid
      · have inv : P.map f.inv q = p := by
          rw [← fp]
          change (P.map f.hom ≫ P.map f.inv) p = p
          rw [← P.map_comp, f.hom_inv_id, P.map_id]
          rfl
        change P.map (f.inv ≫ g.hom) q = q
        rw [P.map_comp]
        change P.map g.hom (P.map f.inv q) = q
        rw [inv, hg.1]
      · intro y
        obtain ⟨i, rfl⟩ := b.surjective y
        have inv : T.map f.inv (b i) = a i := by
          rw [← ft i]
          change (T.map f.hom ≫ T.map f.inv) (a i) = a i
          rw [← T.map_comp, f.hom_inv_id, T.map_id]
          rfl
        change T.map (f.inv ≫ g.hom) (b i) = b i
        rw [T.map_comp]
        change T.map g.hom (T.map f.inv (b i)) = b i
        rw [inv, hg.2 i]
    have he := congrArg (fun h : Y ≅ Y => f.hom ≫ h.hom) e
    apply Iso.ext
    simpa using he
  have fixed (σ : G) := unique (σ • f) ⟨gp σ, gt σ⟩
  refine ⟨⟨f, ⟨fp, ft⟩, unique⟩, fixed, ?_⟩
  intro D inst L σ
  rw [fixed σ]

end Q473Plus.Cad
