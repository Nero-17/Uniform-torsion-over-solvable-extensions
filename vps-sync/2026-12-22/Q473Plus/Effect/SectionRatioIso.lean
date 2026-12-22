import Q473Plus.Effect.SectionField
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {D E : X.Modules}

private def genericMap (f : D ⟶ E) :
    D.presheaf.stalk (genericPoint X) ⟶ E.presheaf.stalk (genericPoint X) :=
  (TopCat.Presheaf.stalkFunctor Ab (genericPoint X)).map
    ((PresheafOfModules.toPresheaf _).map f.val)

private theorem genericMap_germ (f : D ⟶ E) (U : X.Opens)
    (h : genericPoint X ∈ U) (s : Γ(D,U)) :
    genericMap f (D.presheaf.germ U _ h s) = E.presheaf.germ U _ h (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) h
    (show D.presheaf ⟶ E.presheaf from (PresheafOfModules.toPresheaf _).map f.val) s

private theorem genericMap_smul (f : D ⟶ E) (s : Γ(D,⊤)) (z : X.functionField) :
    genericMap f (z • genericValue D s) = z • genericValue E (f.app ⊤ s) := by
  obtain ⟨U,h,r,rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) z
  let i := homOfLE (show U ≤ ⊤ from le_top)
  unfold genericValue
  rw [← D.presheaf.germ_res_apply i _ h, ← E.presheaf.germ_res_apply i _ h]
  erw [← (underlyingModule D).germ_smul _ U h, ← (underlyingModule E).germ_smul _ U h]
  erw [genericMap_germ f U h]
  apply congrArg (E.presheaf.germ U _ h)
  exact (map_smul (f.val.app (op U)).hom r _).trans
    (congrArg (fun v : Γ(E,U) => r • v)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.val.naturality i.op)) s))

private theorem ratios_subset (e : D ≅ E) : allSectionRatios D ⊆ allSectionRatios E := by
  rintro z ⟨s, nz, w, hw⟩
  refine ⟨e.hom.app ⊤ s, ?_, e.hom.app ⊤ w, ?_⟩
  · intro h
    apply nz
    have he := congrArg (genericMap e.inv) h
    unfold genericValue at he
    erw [genericMap_germ e.inv ⊤ trivial, map_zero] at he
    change genericValue D ((e.hom ≫ e.inv).app ⊤ s) = 0 at he
    rw [e.hom_inv_id] at he
    exact he
  · change genericValue D w = z • genericValue D s at hw
    exact (genericMap_germ e.hom ⊤ trivial w).symm.trans
      ((congrArg (genericMap e.hom) hw).trans (genericMap_smul e.hom s z))

theorem allSectionRatios_iso (e : D ≅ E) : allSectionRatios D = allSectionRatios E :=
  Set.Subset.antisymm (ratios_subset e) (ratios_subset e.symm)
end
end Q473Plus.Effect.Payload
