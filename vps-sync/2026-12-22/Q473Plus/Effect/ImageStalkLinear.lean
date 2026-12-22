import Q473Plus.Effect.SectionField

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Opposite Q473Plus.Effect.Payload
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {N M : X.Modules}

def imageStalk (j : N ⟶ M) :
    N.presheaf.stalk (genericPoint X) ⟶ M.presheaf.stalk (genericPoint X) :=
  (TopCat.Presheaf.stalkFunctor Ab (genericPoint X)).map ((Scheme.Modules.toPresheaf X).map j)

theorem imageStalk_germ (j : N ⟶ M) (U : X.Opens)
    (h : genericPoint X ∈ U) (s : Γ(N,U)) :
    imageStalk j (N.presheaf.germ U _ h s) = M.presheaf.germ U _ h (j.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) h
    (show N.presheaf ⟶ M.presheaf from (Scheme.Modules.toPresheaf X).map j) s

theorem imageStalk_top (j : N ⟶ M) (t : Γ(N,⊤)) :
    imageStalk j (N.presheaf.germ ⊤ (genericPoint X) trivial t) =
      M.presheaf.germ ⊤ (genericPoint X) trivial (Scheme.Modules.Hom.app j ⊤ t) :=
  imageStalk_germ j ⊤ trivial t

theorem imageStalk_smul (j : N ⟶ M) (x : X.functionField)
    (s : N.presheaf.stalk (genericPoint X)) :
    imageStalk j (x • s) = x • imageStalk j s := by
  obtain ⟨U,hU,r,rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) x
  obtain ⟨V,hV,t,rfl⟩ := N.presheaf.exists_germ_eq (x := genericPoint X) s
  have h : genericPoint X ∈ U ⊓ V := ⟨hU,hV⟩
  let i := homOfLE (inf_le_left : U ⊓ V ≤ U)
  let l := homOfLE (inf_le_right : U ⊓ V ≤ V)
  rw [← X.presheaf.germ_res_apply i _ h, ← N.presheaf.germ_res_apply l _ h]
  erw [← (underlyingModule N).germ_smul _ _ h, imageStalk_germ j _ h,
    imageStalk_germ j _ h, ← (underlyingModule M).germ_smul _ _ h]
  apply congrArg (M.presheaf.germ _ _ h)
  exact map_smul (j.val.app (op (U ⊓ V))).hom _ _

end
end Q473Plus.Effect.Degree
