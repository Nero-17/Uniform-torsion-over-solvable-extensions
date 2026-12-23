import Mathlib
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace Q473.CE74.Dense2435
universe u
variable {X : Scheme.{u}} [IsIntegral X] {I : Type u} {U : I → X.Opens}
  {N : SheafOfModules.{u} X.ringCatSheaf}

abbrev sec (N : SheafOfModules.{u} X.ringCatSheaf) (V : X.Opens) := N.val.obj (op V)

def res (N : SheafOfModules.{u} X.ringCatSheaf) {V W : X.Opens} (h : W ≤ V)
    (x : sec N V) : sec N W := N.val.map (homOfLE h).op x

theorem trans {V W T : X.Opens} (a : W ≤ V) (b : T ≤ W) (x : sec N V) :
    res N b (res N a x) = res N (b.trans a) x :=
  (N.val.map_comp_apply (homOfLE a).op (homOfLE b).op x).symm

structure Frames (U : I → X.Opens) (N : SheafOfModules.{u} X.ringCatSheaf) where
  cover : iSup U = ⊤
  coeff : ∀ i V, V ≤ U i → sec N V ≃ Γ(X, V)
  nat : ∀ i V W (a : V ≤ U i) (b : W ≤ V) (x : sec N V),
    X.presheaf.map (homOfLE b).op (coeff i V a x) = coeff i W (b.trans a) (res N b x)

variable (F : Frames U N)
include F

theorem restrictNonempty {V W : X.Opens} (h : W ≤ V) [hw : Nonempty W] :
    Function.Injective (res N h) := by
  intro x y hxy
  let A : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.val.presheaf, N.isSheaf⟩
  have cov : V ≤ ⨆ i, V ⊓ U i := by rw [← inf_iSup_eq, F.cover, inf_top_eq]
  apply A.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left) cov x y
  intro i
  let T := V ⊓ U i
  change res N (inf_le_left : T ≤ V) x = res N (inf_le_left : T ≤ V) y
  apply (F.coeff i T inf_le_right).injective
  rcases T.carrier.eq_empty_or_nonempty with he | ht
  · have empty : T = ⊥ := SetLike.ext' he
    haveI : Subsingleton Γ(X, T) := CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty empty)
    exact Subsingleton.elim _ _
  · obtain ⟨z, hz, hzW⟩ := nonempty_preirreducible_inter T.isOpen W.isOpen ht (by simpa using hw)
    haveI : Nonempty (T ⊓ W : X.Opens) := ⟨⟨z, hz, hzW⟩⟩
    apply map_injective_of_isIntegral X (homOfLE (inf_le_left : T ⊓ W ≤ T))
    rw [F.nat, F.nat, trans, trans]
    have eq := congrArg (res N (inf_le_right : T ⊓ W ≤ W)) hxy
    rw [trans, trans] at eq
    exact congrArg (F.coeff i _ _) eq

theorem faithful (D : X.Opens) (hd : Dense (D : Set X)) (V : X.Opens) :
    Function.Injective (res N (inf_le_left : V ⊓ D ≤ V)) := by
  rcases V.carrier.eq_empty_or_nonempty with he | hv
  · have empty : V = ⊥ := SetLike.ext' he
    subst V
    intro x y e
    let A : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.val.presheaf, N.isSheaf⟩
    apply A.eq_of_locally_eq' (fun _ : Empty => (⊥ : X.Opens)) ⊥ (fun _ => 𝟙 _) bot_le x y
    intro i
    exact i.elim
  · obtain ⟨z,hz,hzD⟩ := hd.inter_open_nonempty V V.isOpen hv
    haveI : Nonempty (V ⊓ D : X.Opens) := ⟨⟨z,hz,hzD⟩⟩
    exact restrictNonempty F inf_le_left

theorem germ {V : X.Opens} (x : X) (hx : x ∈ V) :
    Function.Injective (TopCat.Presheaf.germ (N.val.presheaf : TopCat.Presheaf AddCommGrpCat.{u} X) V x hx) := by
  intro a b hab
  obtain ⟨W, hw, i, j, e⟩ := TopCat.Presheaf.germ_eq (N.val.presheaf : TopCat.Presheaf AddCommGrpCat.{u} X) x hx hx a b hab
  cases Subsingleton.elim i j
  haveI : Nonempty W := ⟨⟨x, hw⟩⟩
  exact restrictNonempty F (leOfHom i) e

theorem genericGerm (V : X.Opens) [hv : Nonempty V] :
    Function.Injective (TopCat.Presheaf.germ (N.val.presheaf : TopCat.Presheaf AddCommGrpCat.{u} X) V (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hv))) :=
  germ F _ _

theorem genericCoefficient (V : X.Opens) (i : I) [Nonempty (V ⊓ U i : X.Opens)] :
    Function.Injective (fun x : sec N V => X.germToFunctionField (V ⊓ U i)
      (F.coeff i _ inf_le_right (res N inf_le_left x))) :=
  (X.germToFunctionField_injective _).comp
    ((F.coeff i _ inf_le_right).injective.comp (restrictNonempty F inf_le_left))

end Q473.CE74.Dense2435
