import Q473Plus.Effect.SheafRecipe

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry

theorem global_tensor_glue {X : Scheme.{0}} [IsIntegral X] {ι : Type}
    (M : X.Modules) (U : ι → X.Opens) (cover : iSup U = ⊤) (w : ∀ i, Γ(M,U i))
    (h : ∀ i j,
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j)) :
    ∃ s : Γ(M,⊤), ∀ i, M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s = w i := by
  exact (TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ U ⊤
    (fun i => homOfLE le_top) (by simp [cover]) w h).exists

end Q473Plus.Effect.Degree

