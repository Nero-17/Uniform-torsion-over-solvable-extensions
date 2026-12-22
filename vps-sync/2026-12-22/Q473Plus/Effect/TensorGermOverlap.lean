import Q473Plus.Effect.DeterminantNorm

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry

theorem germ_overlap {X : Scheme.{0}} [IsIntegral X] {ι : Type} (M : X.Modules)
    (U : ι → X.Opens) (hp : ∀ i, genericPoint X ∈ U i) (w : ∀ i, Γ(M,U i))
    {t : M.presheaf.stalk (genericPoint X)}
    (hw : ∀ i, M.presheaf.germ (U i) (genericPoint X) (hp i) (w i) = t)
    (hz : ∀ V : X.Opens, ∀ hv : genericPoint X ∈ V,
      Function.Injective (M.presheaf.germ V (genericPoint X) hv))
    (i j : ι) :
    M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j) := by
  have h : genericPoint X ∈ U i ⊓ U j := ⟨hp i,hp j⟩
  apply hz _ h
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) (genericPoint X) h) (w i)
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (genericPoint X) h) (w j)
  rw [ConcreteCategory.comp_apply] at hi hj
  exact (hi.trans (hw i)).trans (hj.trans (hw j)).symm

end Q473Plus.Effect.Degree

