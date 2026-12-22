import Q473Plus.Effect.TransitionRule
import Q473Plus.Effect.FrameRatio
import Q473Plus.Effect.IsoTransition
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Module
variable {X : Scheme.{0}} [IsIntegral X] {J : Type} {U : J → X.Opens}
  [∀ i, Nonempty (U i)] [∀ i j, Nonempty (U i ⊓ U j : X.Opens)]
  {V : Type} [AddCommGroup V] [Module X.functionField V] {n : ℕ}

theorem determinant_norm (a : Transitions U) (hp : ∀ i, genericPoint X ∈ U i)
    (b : J → Basis (Fin n) X.functionField V) (ref : Basis (Fin n) X.functionField V)
    (det : ∀ i j, X.germToFunctionField (U i ⊓ U j) (a.val i j) = (b j).det (b i))
    (i j : J) :
    (frameRatio (b i) ref : X.functionField) • a.line.presheaf.germ _ _ (hp i)
        (frameOfIso a.line (U i) (a.triv i)) =
    (frameRatio (b j) ref : X.functionField) • a.line.presheaf.germ _ _ (hp j)
        (frameOfIso a.line (U j) (a.triv j)) := by
  let p := genericPoint X
  let M := a.line
  let u := fun i => frameOfIso M (U i) (a.triv i)
  have h : p ∈ U i ⊓ U j := ⟨hp i,hp j⟩
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) p h) (u i)
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) p h) (u j)
  rw [ConcreteCategory.comp_apply] at hi hj
  have rule : M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (u i) =
      a.val i j • M.presheaf.map (homOfLE inf_le_right).op (u j) := a.frame_rule i j
  rw [rule] at hi
  have g := ((underlyingModule M).germ_smul p _ h (a.val i j)
    (M.presheaf.map (homOfLE inf_le_right).op (u j))).symm.trans hi
  change X.germToFunctionField _ (a.val i j) • M.presheaf.germ _ p h
    (M.presheaf.map (homOfLE inf_le_right).op (u j)) = M.presheaf.germ _ p (hp i) (u i) at g
  rw [hj,det] at g
  change (b i).det ref • M.presheaf.germ _ p (hp i) (u i) =
    (b j).det ref • M.presheaf.germ _ p (hp j) (u j)
  rw [← g,smul_smul,mul_comm,(b j).det_mul_det]
end Q473Plus.Effect.Payload
