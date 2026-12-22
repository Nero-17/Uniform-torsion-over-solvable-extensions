import Q473Plus.Effect.StalkSpan
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

set_option maxHeartbeats 1200000 in
noncomputable def stalkSpanSheaf {X : Scheme.{0}} [IsIntegral X] (N : X.Modules)
    (t : N.presheaf.stalk (genericPoint X)) : SheafOfModules.Submodule N where
  obj V := {
    carrier := {s | ∀ h : genericPoint X ∈ V.unop,
      N.presheaf.germ V.unop (genericPoint X) h s ∈
        Submodule.span X.functionField ({t} : Set (stalkSpace N (genericPoint X)))}
    zero_mem' := by
      intro h
      erw [map_zero]
      exact Submodule.zero_mem _
    add_mem' := by
      intro s u hs hu h
      erw [map_add]
      exact Submodule.add_mem _ (hs h) (hu h)
    smul_mem' := by
      intro a s hs h
      erw [(underlyingModule N).germ_smul (genericPoint X) V.unop h a s]
      exact Submodule.smul_mem _ (X.presheaf.germ V.unop (genericPoint X) h a : X.functionField) (hs h)
  }
  map := by
    intro V W f s hs h
    have e := ConcreteCategory.congr_hom (N.presheaf.germ_res f.unop (genericPoint X) h) s
    erw [ConcreteCategory.comp_apply] at e
    exact (congrArg (fun u => u ∈ Submodule.span X.functionField
      ({t} : Set (stalkSpace N (genericPoint X)))) e).mpr (hs (f.unop.le h))
  isSheaf := by
    intro V s hs h
    obtain ⟨U, f, hf, hu⟩ := hs (genericPoint X) h
    have e := ConcreteCategory.congr_hom (N.presheaf.germ_res f (genericPoint X) hu) s
    erw [ConcreteCategory.comp_apply] at e
    exact (congrArg (fun u => u ∈ Submodule.span X.functionField
      ({t} : Set (stalkSpace N (genericPoint X)))) e).mp (hf hu)

end Q473Plus.Effect.Degree

