import Q473Plus.Effect.GenericLift
namespace Q473Plus.Effect.Degree
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Payload
theorem generic_local_glue {X : Scheme.{0}} [IsIntegral X]
    (U : X.Opens) (hu : genericPoint X ∈ U) (v : X.functionField)
    (loc : ∀ x ∈ U, ∃ (W : X.Opens) (_ : x ∈ W) (_ : W ≤ U)
      (hw : genericPoint X ∈ W) (r : Γ(X,W)), X.presheaf.germ W _ hw r = v) :
    ∃ r : Γ(X,U), X.presheaf.germ U _ hu r = v := by
  choose W mem sub hg r e using fun x : U => loc x x.property
  have ne : ∀ x : U, Nonempty (W x) := fun x => ⟨⟨x,mem x⟩⟩
  have val (x : U) : X.germToFunctionField (W x) (r x) = v := e x
  have cov : U ≤ iSup W := fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf W r := by
    intro i j
    apply generic_ext
    intro _
    exact (generic_res (inf_le_left : W i ⊓ W j ≤ W i) (r i)).trans ((val i).trans
      ((val j).symm.trans (generic_res (inf_le_right : W i ⊓ W j ≤ W j) (r j)).symm))
  obtain ⟨s,hs,_⟩ := X.sheaf.existsUnique_gluing' W U (fun x => homOfLE (sub x)) cov r compat
  let x : U := ⟨genericPoint X,hu⟩
  have : Nonempty U := ⟨x⟩
  exact ⟨s,(generic_res (sub x) s).symm.trans
    ((congrArg (X.germToFunctionField (W x)) (hs x)).trans (val x))⟩
#print axioms generic_local_glue
end Q473Plus.Effect.Degree
