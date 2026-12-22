import Q473Plus.Effect.GlobalTensorGlue
import Q473Plus.Effect.TensorGermOverlap
import Q473Plus.Effect.GlobalTensorImage

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} [IsIntegral X] {ι I : Type} [Finite I]

theorem glued_tensor_image (M : X.Modules) (U : ι → X.Opens) (cover : iSup U = ⊤)
    (hp : ∀ i, genericPoint X ∈ U i)
    (t : I → M.presheaf.stalk (genericPoint X))
    (w : ∀ a : I, ∀ i, Γ(M,U i))
    (hw : ∀ a i, M.presheaf.germ (U i) (genericPoint X) (hp i) (w a i) = t a)
    (hz : ∀ V : X.Opens, ∀ hv : genericPoint X ∈ V,
      Function.Injective (M.presheaf.germ V (genericPoint X) hv)) :
    ∃ (N : X.Modules) (j : N ⟶ M) (s : I → N.sections),
      Mono j ∧ Epi (N.freeHomEquiv.symm s) ∧
      ∀ a, M.presheaf.germ ⊤ (genericPoint X) trivial
        (Scheme.Modules.Hom.app j ⊤ ((s a).val (.op ⊤))) = t a := by
  choose z h using fun a => global_tensor_glue M U cover (w a)
    (germ_overlap M U hp (w a) (hw a) hz)
  obtain ⟨N,j,s,mono,epi,eq⟩ := global_tensor_image M z
  refine ⟨N,j,s,mono,epi,fun a => ?_⟩
  rw [eq]
  have mem : genericPoint X ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  have he := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (le_top : U i ≤ ⊤)) (genericPoint X) hi) (z a)
  rw [ConcreteCategory.comp_apply, h] at he
  exact he.symm.trans (hw a i)
end Q473Plus.Effect.Degree
