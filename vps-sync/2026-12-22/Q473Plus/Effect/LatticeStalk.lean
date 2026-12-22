import Q473Plus.Effect.LatticeSheaf
namespace Q473Plus.Effect.Degree.Lattices
open CategoryTheory AlgebraicGeometry Opposite Payload
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {V : Type} [AddCommGroup V] [Module X.functionField V]
  (L : Lattices X V)
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
def valAt (U : X.Opens) (h : genericPoint X ∈ U) (s : Γ(L.bundle,U)) : V :=
  (show L.value U from s).val ⟨h⟩

theorem val_eq {U W : X.Opens} {h : genericPoint X ∈ U} {k : genericPoint X ∈ W}
    (s : Γ(L.bundle,U)) (t : Γ(L.bundle,W))
    (e : L.bundle.presheaf.germ U _ h s = L.bundle.presheaf.germ W _ k t) :
    L.valAt U h s = L.valAt W k t := by
  obtain ⟨Z,hz,i,j,eq⟩ := L.bundle.presheaf.germ_eq _ h k s t e
  exact congrArg (L.valAt Z hz) eq

theorem germ_inj (U : X.Opens) (h : genericPoint X ∈ U) :
    Function.Injective (L.bundle.presheaf.germ U _ h) := by
  intro s t e
  apply Subtype.ext
  funext _
  exact L.val_eq s t e

theorem stalk_iso (full : ∀ v, ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ x ∈ U, v ∈ L.atPoint x) :
    ∃ e : V ≃ₗ[X.functionField] stalkSpace L.bundle (genericPoint X),
      ∀ U : X.Opens, ∀ h : genericPoint X ∈ U,
        Set.range (L.bundle.presheaf.germ U _ h) = e '' {v | ∀ x ∈ U, v ∈ L.atPoint x} := by
  let M := L.bundle
  choose U h s hs using fun x : stalkSpace M (genericPoint X) => M.presheaf.exists_germ_eq (x := genericPoint X) x
  let f := fun x => L.valAt (U x) (h x) (s x)
  have ev (W : X.Opens) (hw : genericPoint X ∈ W) (t : Γ(M,W)) :
      f (M.presheaf.germ W _ hw t) = L.valAt W hw t := L.val_eq _ _ (hs _)
  have inject : Function.Injective f := by
    intro x y eq
    let W := U x ⊓ U y
    have hw : genericPoint X ∈ W := ⟨h x,h y⟩
    have e : M.presheaf.map (homOfLE (inf_le_left : W ≤ U x)).op (s x) =
        M.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op (s y) := by
      apply Subtype.ext
      funext _
      exact eq
    have he := congrArg (M.presheaf.germ W _ hw) e
    rw [M.presheaf.germ_res_apply,M.presheaf.germ_res_apply,hs,hs] at he
    exact he
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨W,hw,reg⟩ := full v
    let t : L.value W := ⟨fun _ => v,fun _ => reg⟩
    exact ⟨_,ev W hw t⟩
  let F : stalkSpace M (genericPoint X) →ₗ[X.functionField] V := {
    toFun := f
    map_add' := by
      intro x y
      let W := U x ⊓ U y
      have hw : genericPoint X ∈ W := ⟨h x,h y⟩
      let a := M.presheaf.map (homOfLE (inf_le_left : W ≤ U x)).op (s x)
      let b := M.presheaf.map (homOfLE (inf_le_right : W ≤ U y)).op (s y)
      have e := ev W hw (a+b)
      rw [map_add] at e
      unfold a b at e
      rw [M.presheaf.germ_res_apply,M.presheaf.germ_res_apply,hs,hs] at e
      exact e
    map_smul' := by
      intro r x
      obtain ⟨A,ha,t,rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
      let W := A ⊓ U x
      have hw : genericPoint X ∈ W := ⟨ha,h x⟩
      let a := X.presheaf.map (homOfLE (inf_le_left : W ≤ A)).op t
      let b := M.presheaf.map (homOfLE (inf_le_right : W ≤ U x)).op (s x)
      have e := ev W hw (a • b)
      erw [(underlyingModule M).germ_smul _ W hw a b] at e
      change f ((X.presheaf.germ W _ hw a : X.functionField) • M.presheaf.germ W _ hw b) =
        (X.presheaf.germ W _ hw a : X.functionField) • f x at e
      unfold a b at e
      rw [X.presheaf.germ_res_apply,M.presheaf.germ_res_apply,hs] at e
      exact e }
  let e := LinearEquiv.ofBijective F ⟨inject,surj⟩
  refine ⟨e.symm,?_⟩
  intro W hw
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨e _,?_,e.symm_apply_apply _⟩
    change ∀ x ∈ W, f (M.presheaf.germ W _ hw t) ∈ L.atPoint x
    rw [ev]
    exact (show L.value W from t).property ⟨hw⟩
  · rintro ⟨v,hv,rfl⟩
    let t : L.value W := ⟨fun _ => v,fun _ => hv⟩
    exact ⟨t,e.eq_symm_apply.mpr (ev W hw t)⟩
#print axioms stalk_iso
end
end Q473Plus.Effect.Degree.Lattices
