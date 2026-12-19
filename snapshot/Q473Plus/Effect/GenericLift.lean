import Q473Plus.Effect.AffineTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] (V : X.Opens) (D : X.functionField → X.functionField)

theorem generic_ext {W : X.Opens} {a b : Γ(X,W)}
    (h : ∀ _ : Nonempty W, X.germToFunctionField W a = X.germToFunctionField W b) : a = b := by
  by_cases he : Nonempty W
  · exact X.germToFunctionField_injective W (h he)
  · apply TopCat.Presheaf.section_ext X.sheaf
    intro p hp
    exact (he ⟨⟨p,hp⟩⟩).elim

theorem generic_res {U W : X.Opens} [Nonempty U] [Nonempty W] (g : W ≤ U) (s : Γ(X,U)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE g).op s) = X.germToFunctionField U s :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
      (by simpa using (show Nonempty W from inferInstance)))) s

theorem generic_lift (regular : ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → U ≤ V →
    ∀ y : Γ(X,U), ∃ z : Γ(X,U), X.germToFunctionField U z = D (X.germToFunctionField U y))
    (W : X.Opens) (g : W ≤ V) (s : Γ(X,W)) :
    ∃ z : Γ(X,W), ∀ _ : Nonempty W, X.germToFunctionField W z = D (X.germToFunctionField W s) := by
  choose U aff mem sub using fun p : W => exists_isAffineOpen_mem_and_subset p.property
  have sub' (p : W) : U p ≤ W := sub p
  have ne : ∀ p : W, Nonempty (U p) := fun p => ⟨⟨p,mem p⟩⟩
  choose z hz using fun p : W => regular (U p) (aff p) ((sub' p).trans g)
    (X.presheaf.map (homOfLE (sub' p)).op s)
  have val (p : W) [Nonempty W] :
      X.germToFunctionField (U p) (z p) = D (X.germToFunctionField W s) := by
    exact (hz p).trans (congrArg D (generic_res (sub' p) s))
  have cov : W ≤ iSup U := fun p hp => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p,hp⟩,mem _⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf U z := by
    intro i j
    have : Nonempty W := ⟨i⟩
    apply generic_ext
    intro _
    exact (generic_res (inf_le_left : U i ⊓ U j ≤ U i) (z i)).trans ((val i).trans
      ((val j).symm.trans (generic_res (inf_le_right : U i ⊓ U j ≤ U j) (z j)).symm))
  obtain ⟨t,ht,_⟩ := X.sheaf.existsUnique_gluing' U W (fun p => homOfLE (sub' p)) cov z compat
  refine ⟨t,fun h => ?_⟩
  let p := h.some
  have : Nonempty (U p) := ne p
  exact (generic_res (sub' p) t).symm.trans ((congrArg (X.germToFunctionField (U p)) (ht p)).trans (val p))
end
end Q473Plus.Effect.Payload
