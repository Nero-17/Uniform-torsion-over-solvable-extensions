import Q473Plus.Effect.TransitionTriv
namespace Q473Plus.Effect.Payload.Transitions
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} (a : Transitions U)

theorem frame_res (i : J) {V : X.Opens} (g : V ≤ U i) :
    a.line.presheaf.map (homOfLE g).op (frameOfIso a.line (U i) (a.triv i)) =
      a.embed V ((a.coordIso V ⟨i,g⟩).symm 1) := by
  rw [frame_eq,embed_res]
  apply congrArg (a.embed V)
  apply (a.coordIso V (down g ⟨i,le_rfl⟩)).injective
  rw [restrict_ext,LinearEquiv.apply_symm_apply,map_one]
  exact ((a.coordIso V ⟨i,g⟩).apply_symm_apply 1).symm

theorem frame_rule (i j : J) :
    a.line.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (frameOfIso a.line (U i) (a.triv i)) =
    a.val i j • a.line.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
      (frameOfIso a.line (U j) (a.triv j)) := by
  rw [frame_res,frame_res,← embed_smul]
  apply congrArg (a.embed _)
  apply (a.coordIso (U i ⊓ U j) ⟨j,inf_le_right⟩).injective
  rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  change 1 * X.presheaf.map (𝟙 (op (U i ⊓ U j))) (a.val i j) = _
  rw [one_mul,X.presheaf.map_id]
  rfl
end
end Q473Plus.Effect.Payload.Transitions
