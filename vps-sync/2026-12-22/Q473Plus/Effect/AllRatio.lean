import Q473Plus.Effect.AtlasPresentation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {I R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
  (g : X ⟶ projective I)

abbrev allRatio (i : I) (j : live g) : Γ(X,projectiveOpen g j) :=
  g.app _ (coordRatio i j.val)

theorem all_ratio_mul (i : I) (j k : live g) :
    let V := projectiveOpen g j ⊓ projectiveOpen g k
    let a := homOfLE (inf_le_left : V ≤ projectiveOpen g j)
    let b := homOfLE (inf_le_right : V ≤ projectiveOpen g k)
    X.presheaf.map a.op (allRatio g i j) * X.presheaf.map b.op (allRatio g j.val k) =
      X.presheaf.map b.op (allRatio g i k) := by
  let V := projectiveOpen g j ⊓ projectiveOpen g k
  have hp : genericPoint X ∈ V := ⟨live_point g j,live_point g k⟩
  apply germ_injective_of_isIntegral X (genericPoint X) hp
  rw [map_mul]
  have aux {W : X.Opens} (a : V ⟶ W) (s : Γ(X,W)) :
      X.presheaf.germ V (genericPoint X) hp (X.presheaf.map a.op s) =
        X.presheaf.germ W (genericPoint X) (leOfHom a hp) s :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res a _ hp) s
  dsimp only
  rw [aux,aux,aux]
  have q := congrArg (g.stalkMap (genericPoint X)) (ratio_mul (g (genericPoint X))
    i j.val k.val (live_point g j) (live_point g k))
  erw [map_mul,g.germ_stalkMap_apply,g.germ_stalkMap_apply,g.germ_stalkMap_apply] at q
  exact q

theorem all_ratio_self (j : live g) : allRatio g j.val j = 1 := by
  apply germ_injective_of_isIntegral X (genericPoint X) (live_point g j)
  rw [map_one]
  change ratioGeneric g j j = 1
  rw [projective_ratios,div_self (pivots g j).ne_zero]
end
end Q473Plus.Effect.Payload
