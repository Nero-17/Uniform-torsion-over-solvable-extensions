import Q473Plus.Effect.IsoFrame
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J S : Type} [Field S]
  (M : X.Modules) (U : J → X.Opens)
  (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)

theorem iso_transition (p : X) (hp : ∀ i, p ∈ U i) (e : X.presheaf.stalk p ≃+* S)
    (v : stalkSpace M p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)
    (factor : J → S)
    (norm : ∀ i, e (v (M.presheaf.germ (U i) p (hp i) (frameOfIso M (U i) (f i)))) *
      factor i = 1) (i j : J) :
    ∃ a : Γ(X,U i ⊓ U j),
      e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ a) * factor i = factor j ∧
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (frameOfIso M (U i) (f i)) =
      a • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (frameOfIso M (U j) (f j)) := by
  let u := fun i => frameOfIso M (U i) (f i)
  have h : p ∈ U i ⊓ U j := ⟨hp i,hp j⟩
  obtain ⟨a,ha⟩ := iso_local_frame M (U j) (f j) _ (inf_le_right : U i ⊓ U j ≤ U j)
    (M.presheaf.map (homOfLE inf_le_left).op (u i))
  refine ⟨a,?_,ha.symm⟩
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) p h) (u i)
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) p h) (u j)
  rw [ConcreteCategory.comp_apply] at hi hj
  rw [← ha] at hi
  have g := ((underlyingModule M).germ_smul p _ h a
    (M.presheaf.map (homOfLE inf_le_right).op (u j))).symm.trans hi
  change X.presheaf.germ _ p h a • M.presheaf.germ _ p h
    (M.presheaf.map (homOfLE inf_le_right).op (u j)) = M.presheaf.germ _ p (hp i) (u i) at g
  rw [hj] at g
  have q := congrArg (fun z => e (v z)) g
  simp only [map_smul,smul_eq_mul,map_mul] at q

  have w := norm i
  change e (v (M.presheaf.germ _ p (hp i) (u i))) * factor i = 1 at w
  rw [← q] at w
  have z := norm j
  change e (v (M.presheaf.germ _ p (hp j) (u j))) * factor j = 1 at z
  linear_combination (factor j) * w - (e (X.presheaf.germ _ p h a) * factor i) * z
end
end Q473Plus.Effect.Payload
