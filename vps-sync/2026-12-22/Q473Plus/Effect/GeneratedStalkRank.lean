import Q473Plus.Effect.GeneratedSubsheaf
import Q473Plus.Effect.StalkSpanSheaf
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {I : Type}

set_option backward.isDefEq.respectTransparency false in
theorem generated_stalk_rank (N : X.Modules) (s : I → N.sections)
    (epi : Epi (N.freeHomEquiv.symm s))
    (t : N.presheaf.stalk (genericPoint X)) (ht : t ≠ 0)
    (he : ∀ a, ∃ r : X.functionField, r • t =
      N.presheaf.germ ⊤ (genericPoint X) trivial ((s a).val (.op ⊤))) :
    Module.finrank X.functionField (stalkSpace N (genericPoint X)) = 1 := by
  let P := stalkSpanSheaf N t
  have mem : ∀ a V, (s a).val V ∈ P.obj V := by
    intro a V h
    obtain ⟨r,hr⟩ := he a
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,hr.trans ?_⟩
    let f := homOfLE (le_top : V.unop ≤ ⊤)
    have eq := ConcreteCategory.congr_hom (N.presheaf.germ_res f (genericPoint X) h)
      ((s a).val (.op ⊤))
    rw [ConcreteCategory.comp_apply] at eq
    have e : N.presheaf.map f.op ((s a).val (.op ⊤)) = (s a).val V :=
      (s a).property f.op
    rw [e] at eq
    exact eq.symm
  apply (finrank_eq_one_iff_of_ne_zero t ht).mpr
  apply top_unique
  intro y _
  obtain ⟨V,h,u,rfl⟩ := N.presheaf.exists_germ_eq (x := genericPoint X) y
  exact generatedSubsheaf N s epi P mem (.op V) u h
end Q473Plus.Effect.Degree
