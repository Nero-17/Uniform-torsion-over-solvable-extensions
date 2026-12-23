import Mathlib
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace Q473.CE74.FrameGlue
universe u
variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
  {M N : SheafOfModules.{u} X.ringCatSheaf}

abbrev sec (M : SheafOfModules.{u} X.ringCatSheaf) (V : X.Opens) :=
  M.val.obj (op V)

def res (M : SheafOfModules.{u} X.ringCatSheaf) {V W : X.Opens} (h : W ≤ V)
    (x : sec M V) : sec M W := M.val.map (homOfLE h).op x

theorem trans (M : SheafOfModules.{u} X.ringCatSheaf) {V W T : X.Opens}
    (a : W ≤ V) (b : T ≤ W) (x : sec M V) :
    res M b (res M a x) = res M (b.trans a) x :=
  (M.val.map_comp_apply (homOfLE a).op (homOfLE b).op x).symm

structure Charts (U : I → X.Opens) (M N : SheafOfModules.{u} X.ringCatSheaf) where
  cover : iSup U = ⊤
  e : ∀ i V, V ≤ U i → sec M V ≃ₗ[X.ringCatSheaf.obj.obj (op V)] sec N V
  nat : ∀ i V W (a : V ≤ U i) (b : W ≤ V) (x : sec M V),
    res N b (e i V a x) = e i W (b.trans a) (res M b x)
  agree : ∀ i j V (a : V ≤ U i) (b : V ≤ U j) (x : sec M V), e i V a x = e j V b x

namespace Charts
variable (c : Charts U M N)

def ofDense (cover : iSup U = ⊤)
    (e : ∀ i V, V ≤ U i → sec M V ≃ₗ[X.ringCatSheaf.obj.obj (op V)] sec N V)
    (nat : ∀ i V W (a : V ≤ U i) (b : W ≤ V) (x : sec M V),
      res N b (e i V a x) = e i W (b.trans a) (res M b x))
    (D : X.Opens) (faithful : ∀ V : X.Opens, Function.Injective
      (res N (inf_le_left : V ⊓ D ≤ V)))
    (generic : ∀ i j V (a : V ≤ U i) (b : V ≤ U j), V ≤ D →
      ∀ x : sec M V, e i V a x = e j V b x) : Charts U M N where
  cover := cover
  e := e
  nat := nat
  agree i j V a b x := by
    apply faithful V
    rw [nat, nat]
    exact generic i j _ _ _ inf_le_right _

def reverse : Charts U N M where
  cover := c.cover
  e i V a := (c.e i V a).symm
  nat i V W a b x := by
    apply (c.e i W (b.trans a)).injective
    exact (c.nat i V W a b ((c.e i V a).symm x)).symm.trans
      ((congrArg (res N b) ((c.e i V a).apply_symm_apply x)).trans
        ((c.e i W (b.trans a)).apply_symm_apply (res N b x)).symm)
  agree i j V a b x := by
    apply (c.e i V a).injective
    rw [LinearEquiv.apply_symm_apply, c.agree i j V a b, LinearEquiv.apply_symm_apply]

include c in
theorem covers (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := by
  rw [← inf_iSup_eq, c.cover, inf_top_eq]

def ab (P : SheafOfModules.{u} X.ringCatSheaf) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨P.val.presheaf, P.isSheaf⟩

include c in
theorem localEq (P : SheafOfModules.{u} X.ringCatSheaf) (V : X.Opens) (x y : sec P V)
    (h : ∀ i, res P (inf_le_left : V ⊓ U i ≤ V) x = res P inf_le_left y) : x = y :=
  (ab P).eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
    (c.covers V) x y h

theorem glue (V : X.Opens) (x : sec M V) :
    ∃! y : sec N V, ∀ i, res N (inf_le_left : V ⊓ U i ≤ V) y =
      c.e i _ inf_le_right (res M inf_le_left x) := by
  apply (ab N).existsUnique_gluing' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
    (c.covers V) (fun i => c.e i _ inf_le_right (res M inf_le_left x))
  intro i j
  change res N (inf_le_left : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ _) (c.e i _ inf_le_right
    (res M inf_le_left x)) = res N inf_le_right (c.e j _ inf_le_right (res M inf_le_left x))
  rw [c.nat, c.nat, trans, trans]
  exact c.agree i j _ _ _ _

def act (V : X.Opens) (x : sec M V) := (c.glue V x).exists.choose

theorem spec (V : X.Opens) (x : sec M V) (i : I) :
    res N (inf_le_left : V ⊓ U i ≤ V) (c.act V x) =
      c.e i _ inf_le_right (res M inf_le_left x) := (c.glue V x).exists.choose_spec i

theorem onChart (i : I) {V W : X.Opens} (a : W ≤ V) (b : W ≤ U i) (x : sec M V) :
    res N a (c.act V x) = c.e i W b (res M a x) := by
  have h := congrArg (res N (le_inf a b)) (c.spec V x i)
  rw [trans, c.nat, trans] at h
  exact h

theorem natural {V W : X.Opens} (a : W ≤ V) (x : sec M V) :
    c.act W (res M a x) = res N a (c.act V x) := by
  apply c.localEq
  intro i
  rw [c.spec, trans, trans, c.onChart i _ inf_le_right]

def linear (V : X.Opens) : sec M V →ₗ[X.ringCatSheaf.obj.obj (op V)] sec N V where
  toFun := c.act V
  map_add' x y := by
    apply c.localEq
    intro i
    rw [c.spec]
    unfold res
    rw [map_add, map_add]
    change c.e i (V ⊓ U i) inf_le_right
      (res M inf_le_left x + res M inf_le_left y) =
      res N (inf_le_left : V ⊓ U i ≤ V) (c.act V x) + res N inf_le_left (c.act V y)
    exact ((c.e i (V ⊓ U i) inf_le_right).map_add
      (res M (inf_le_left : V ⊓ U i ≤ V) x)
      (res M (inf_le_left : V ⊓ U i ≤ V) y)).trans
      (congrArg₂ (fun a b : sec N (V ⊓ U i) => a + b)
        (c.spec V x i).symm (c.spec V y i).symm)
  map_smul' r x := by
    apply c.localEq
    intro i
    rw [c.spec]
    change c.e i _ inf_le_right (res M inf_le_left (r • x)) =
      res N (inf_le_left : V ⊓ U i ≤ V) (r • c.act V x)
    unfold res
    rw [M.val.map_smul, N.val.map_smul]
    let t := X.ringCatSheaf.obj.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op r
    change c.e i (V ⊓ U i) inf_le_right (t • res M inf_le_left x) =
      t • res N (inf_le_left : V ⊓ U i ≤ V) (c.act V x)
    exact ((c.e i (V ⊓ U i) inf_le_right).map_smul t
      (res M (inf_le_left : V ⊓ U i ≤ V) x)).trans
      (congrArg (fun z : sec N (V ⊓ U i) => t • z) (c.spec V x i).symm)

def arrow : M ⟶ N where
  val := {
    app := fun V => ModuleCat.ofHom (c.linear V.unop)
    naturality := by
      intro V W g
      ext x
      exact c.natural g.unop.le x }

theorem cancel (V : X.Opens) (x : sec M V) : c.reverse.act V (c.act V x) = x := by
  apply c.localEq
  intro i
  rw [c.reverse.spec, c.spec]
  exact (c.e i _ inf_le_right).symm_apply_apply _

def iso : M ≅ N where
  hom := c.arrow
  inv := c.reverse.arrow
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    ext V x
    exact c.cancel V.unop x
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    ext V x
    exact c.reverse.cancel V.unop x

theorem unique :
    ∃! e : M ≅ N, ∀ i V (h : V ≤ U i) (x : sec M V),
        e.hom.val.app (op V) x = c.e i V h x := by
  have loc : ∀ i V (h : V ≤ U i) (x : sec M V),
      c.iso.hom.val.app (op V) x = c.e i V h x := by
    intro i V h x
    apply c.localEq
    intro j
    exact (c.onChart i inf_le_left (inf_le_left.trans h) x).trans
      (c.nat i V _ h inf_le_left x).symm
  refine ⟨c.iso, loc, ?_⟩
  intro e he
  apply CategoryTheory.Iso.ext
  apply SheafOfModules.hom_ext
  ext V x
  apply c.localEq
  intro i
  let g := (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op
  exact (PresheafOfModules.naturality_apply e.hom.val g x).symm.trans
    ((he i _ inf_le_right _).trans ((loc i _ inf_le_right _).symm.trans
      (PresheafOfModules.naturality_apply c.iso.hom.val g x)))

end Charts
end Q473.CE74.FrameGlue
#print axioms Q473.CE74.FrameGlue.Charts.unique
