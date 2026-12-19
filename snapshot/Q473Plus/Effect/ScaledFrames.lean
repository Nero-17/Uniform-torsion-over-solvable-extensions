import Q473Plus.Effect.TrivialFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J S : Type} [Field S]
  (M : X.Modules) (U : J → X.Opens)
  (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)

theorem scaled_transition (p : X) (hp : ∀ i, p ∈ U i) (e : X.presheaf.stalk p ≃+* S)
    (factor : J → S)
    (norm : ∀ i j, e.symm (factor i) • M.presheaf.germ (U i) p (hp i) (frameOfIso M (U i) (f i)) =
      e.symm (factor j) • M.presheaf.germ (U j) p (hp j) (frameOfIso M (U j) (f j)))
    (i j : J) :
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
  have w := norm i j
  change e.symm (factor i) • M.presheaf.germ (U i) p (hp i) (u i) =
    e.symm (factor j) • M.presheaf.germ (U j) p (hp j) (u j) at w
  rw [← g,smul_smul] at w
  letI : IsDomain (X.presheaf.stalk p) := Function.Injective.isDomain e e.injective
  have nz : M.presheaf.germ (U j) p (hp j) (u j) ≠ 0 := by
    intro he
    obtain ⟨V,hV,iV,iW,eq⟩ := M.presheaf.germ_eq _ (hp j) (hp j) (u j) 0
      (by rw [he,map_zero])
    have z := isoCoord_one M (U j) (f j)
    have hv := isoCoord_res M (U j) (f j) (leOfHom iV) (u j)
    rw [show homOfLE (leOfHom iV) = iV from rfl,eq,map_zero] at hv
    rw [show isoCoord M (U j) (f j) (U j) (u j) = 1 from z,map_one] at hv
    have bad : (0 : Γ(X,V ⊓ U j)) = 1 := by
      unfold isoCoord at hv
      erw [map_zero (M.presheaf.map _).hom,map_zero ((f j).hom.val.app _).hom] at hv
      exact hv
    have q := congrArg (X.presheaf.germ (V ⊓ U j) p ⟨hV,hp j⟩) bad
    simpa using q
  have cancel (a b : X.presheaf.stalk p)
      (hab : a • M.presheaf.germ (U j) p (hp j) (u j) =
        b • M.presheaf.germ (U j) p (hp j) (u j)) : a = b := by
    by_contra ne
    have unit : IsUnit (a-b) := by
      have he := (isUnit_iff_ne_zero.mpr (show e (a-b) ≠ 0 by simpa using e.injective.ne (sub_ne_zero.mpr ne))).map e.symm
      simpa using he
    apply nz
    rw [← unit.smul_eq_zero,sub_smul,hab,sub_self]
  have c := cancel _ _ w
  have d := congrArg e c
  simpa [mul_comm] using d
end
end Q473Plus.Effect.Payload
