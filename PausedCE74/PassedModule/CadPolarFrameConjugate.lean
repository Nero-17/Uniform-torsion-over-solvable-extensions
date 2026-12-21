import CadPolarFrameIso

open CategoryTheory
namespace Q473Plus.Cad

universe u v w z

theorem polar_frame_conjugate2970 {C : Type u} [Category.{v} C] {X Y : C}
    (P : C ⥤ Type w) (T : C ⥤ Type z)
    (p : P.obj X) (q : P.obj Y)
    {V : Type*} (a : V ≃ T.obj X) (b : V ≃ T.obj Y)
    (g χ ψ : V ≃ V)
    (rigid : ∀ h : Y ≅ Y, P.map h.hom q = q →
      (∀ y, T.map h.hom y = y) → h = Iso.refl Y)
    (f : X ≅ Y) (fp : P.map f.hom p = q)
    (ft : ∀ i, T.map f.hom (a i) = b (g i))
    (s : X ≅ X) (t : Y ≅ Y)
    (sp : P.map s.hom p = p) (tp : P.map t.hom q = q)
    (sa : ∀ i, T.map s.hom (a i) = a (χ i))
    (tb : ∀ i, T.map t.hom (b i) = b (ψ i))
    (inter : ∀ i, ψ (g i) = g (χ i)) :
    (s.symm ≪≫ f ≪≫ t) = f := by
  have invp : P.map s.inv p = p := by
    calc
      _ = P.map s.inv (P.map s.hom p) := congrArg (P.map s.inv) sp.symm
      _ = p := by
        change (P.map s.hom ≫ P.map s.inv) p = p
        rw [← P.map_comp, s.hom_inv_id, P.map_id]
        rfl
  have hp : P.map (s.symm ≪≫ f ≪≫ t).hom p = q := by
    change P.map (s.inv ≫ f.hom ≫ t.hom) p = q
    rw [P.map_comp, P.map_comp]
    change P.map t.hom (P.map f.hom (P.map s.inv p)) = q
    rw [invp, fp, tp]
  have ht (i : V) : T.map (s.symm ≪≫ f ≪≫ t).hom (a i) = b (g i) := by
    obtain ⟨j, rfl⟩ := χ.surjective i
    have inv : T.map s.inv (a (χ j)) = a j := by
      rw [← sa j]
      change (T.map s.hom ≫ T.map s.inv) (a j) = a j
      rw [← T.map_comp, s.hom_inv_id, T.map_id]
      rfl
    change T.map (s.inv ≫ f.hom ≫ t.hom) (a (χ j)) = _
    rw [T.map_comp, T.map_comp]
    change T.map t.hom (T.map f.hom (T.map s.inv (a (χ j)))) = _
    rw [inv, ft, tb, inter]
  letI : MulAction Unit (X ≅ Y) := {
    smul := fun _ h => h
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have full : (∃! k : X ≅ Y, P.map k.hom p = q ∧ ∀ i, T.map k.hom (a i) = b (g i)) ∧
      (∀ σ : Unit, σ • f = f) ∧
      (∀ {D : Type u} [Category.{v} D] (L : C ⥤ D) (σ : Unit),
        L.mapIso (σ • f) = L.mapIso f) :=
    polar_frame_iso_fixed2970 P T p q a (g.trans b) rigid f fp ft
    (G := Unit) (fun _ => fp) (fun _ => ft)
  exact full.1.unique ⟨hp, ht⟩ ⟨fp, ft⟩

end Q473Plus.Cad
