import Q473Plus.Effect.TransitionRule
import Q473Plus.Effect.GenericCancel
import Q473Plus.Effect.ChartSectionSpace
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

def tableScalars {J F : Type} [Field F] (c : J → J → F) (j₀ : J)
    (nz : ∀ i, c j₀ i ≠ 0) (i : J) : Fˣ := Units.mk0 (c j₀ i) (nz i)

variable {X : Scheme.{0}} [IsIntegral X] {J : Type} {U : J → X.Opens}
    (a : Transitions U) (hp : ∀ i, genericPoint X ∈ U i)
    (c : J → J → X.functionField)
    (hc : ∀ i j, X.presheaf.germ (U i ⊓ U j) (genericPoint X) ⟨hp i,hp j⟩ (a.val i j) = c i j)

include hc in
theorem table_frame (i j : J) :
    c i j • a.line.presheaf.germ _ _ (hp j) (frameOfIso a.line (U j) (a.triv j)) =
    a.line.presheaf.germ _ _ (hp i) (frameOfIso a.line (U i) (a.triv i)) := by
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
  change (X.presheaf.germ _ p h (a.val i j) : X.functionField) • M.presheaf.germ _ p h
    (M.presheaf.map (homOfLE inf_le_right).op (u j)) = M.presheaf.germ _ p (hp i) (u i) at g
  rw [hj, hc] at g
  exact g

include hc in
theorem table_nonzero (j₀ i : J) : c j₀ i ≠ 0 := by
  intro bad
  have h := table_frame a hp c hc j₀ i
  rw [bad, zero_smul] at h
  exact frame_germ_ne a.line (U j₀) (a.triv j₀) (hp j₀) h.symm

include hc in
theorem table_normalization (j₀ : J) (h : J → X.functionFieldˣ) (i k : J) :
    let t := tableScalars c j₀ (table_nonzero a hp c hc j₀)
    chartFactor h t (0,1) i • a.line.presheaf.germ _ _ (hp i) (frameOfIso a.line (U i) (a.triv i)) =
    chartFactor h t (0,1) k • a.line.presheaf.germ _ _ (hp k) (frameOfIso a.line (U k) (a.triv k)) := by
  simp only [chartFactor, zpow_zero, zpow_one, one_mul]
  exact (table_frame a hp c hc j₀ i).trans (table_frame a hp c hc j₀ k).symm

end Q473Plus.Effect.Payload
