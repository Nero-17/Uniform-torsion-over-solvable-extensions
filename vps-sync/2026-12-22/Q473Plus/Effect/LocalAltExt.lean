import Q473Plus.Effect.LocalAlternating
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {M L : X.Modules} {n : ℕ}

theorem local_alt_ext (w : AlternatingSections M L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n), ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
    (V : X.Opens)
    (f : ∀ W : X.Opens, W ≤ V → (Γ(L,W) →ₗ[Γ(X,W)] Γ(L,W)))
    (nat : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(L,U)),
      L.presheaf.map i.op (f U g s) = f W (i.le.trans g) (L.presheaf.map i.op s))
    (ev : ∀ W (g : W ≤ V) v, f W g (w.value W v) = w.value W v) :
    ∀ W (g : W ≤ V) x, f W g x = x := by
  let e : SheafOfModules.over L V ⟶ SheafOfModules.over L V :=
    { val := PresheafOfModules.homMk {
        app := fun W => AddCommGrpCat.ofHom (f W.unop.left W.unop.hom.le).toAddMonoidHom
        naturality := by
          intro U W i
          ext s
          exact (nat U.unop.hom.le i.unop.left s).symm
      } (by intro W r s; exact (f W.unop.left W.unop.hom.le).map_smul r s) }
  let adj := SheafOfModules.overPushforwardOverAdj (R := X.ringCatSheaf) V
  let N : X.Modules := (SheafOfModules.pushforward (SheafOfModules.pushforwardOver
    (R := X.ringCatSheaf) V)).obj (SheafOfModules.over L V)
  let h : L ⟶ N := adj.unit.app L
  let b : AlternatingSections M N n := {
    value := fun U => (show Γ(L,U) →ₗ[Γ(X,U)] Γ(N,U) from
      { toFun := h.app U
        map_add' := fun x y => map_add _ _ _
        map_smul' := fun r s => Scheme.Modules.Hom.app_smul h r s }).compAlternatingMap (w.value U)
    restrict := by
      intro U W i v
      change N.presheaf.map i.op (h.app U (w.value U v)) = h.app W (w.value W (fun a => M.presheaf.map i.op (v a)))
      rw [← w.restrict i v]
      exact (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op) _).symm }
  have ee : e = 𝟙 _ := by
    apply (adj.homEquiv L (SheafOfModules.over L V)).injective
    apply (hw N b).unique
    · intro U v
      let i : ((Over.star V).obj U).left ⟶ U := (Over.forgetAdjStar V).counit.app U
      change f _ ((Over.star V).obj U).hom.le (L.presheaf.map i.op (w.value U v)) =
        L.presheaf.map i.op (w.value U v)
      rw [w.restrict i v,ev]
    · intro U v
      rfl
  intro W g x
  exact ConcreteCategory.congr_hom
    (congrArg (fun a : SheafOfModules.over L V ⟶ SheafOfModules.over L V =>
      a.val.app (op (Over.mk (homOfLE g)))) ee) x
end
end Q473Plus.Effect.Payload
