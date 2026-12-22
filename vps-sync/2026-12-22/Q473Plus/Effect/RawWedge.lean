import Q473Plus.Effect.FixedCanonical
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite exteriorPower
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} (M : X.Modules) (n : ℕ)

def wedgeRes {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    ModuleCat.of Γ(X,U.unop) (⋀[Γ(X,U.unop)]^n Γ(M,U.unop)) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
        (ModuleCat.of Γ(X,V.unop) (⋀[Γ(X,V.unop)]^n Γ(M,V.unop))) := by
  let N := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
        (ModuleCat.of Γ(X,V.unop) (⋀[Γ(X,V.unop)]^n Γ(M,V.unop)))
  let D := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj (M.val.obj V)
  let a : AlternatingMap Γ(X,U.unop) D N (Fin n) :=
    { toFun := fun v => ιMulti Γ(X,V.unop) n (M := Γ(M,V.unop)) v
      map_update_add' := fun v i x y => (ιMulti Γ(X,V.unop) n (M := Γ(M,V.unop))).map_update_add v i x y
      map_update_smul' := fun v i r x => (ιMulti Γ(X,V.unop) n (M := Γ(M,V.unop))).map_update_smul v i (X.presheaf.map f r) x
      map_eq_zero_of_eq' := fun v i j h ne => (ιMulti Γ(X,V.unop) n (M := Γ(M,V.unop))).map_eq_zero_of_eq v h ne }
  let b : Γ(M,U.unop) →ₗ[Γ(X,U.unop)] D := (M.val.map f).hom
  let c : (⋀[Γ(X,U.unop)]^n Γ(M,U.unop)) →ₗ[Γ(X,U.unop)] N := alternatingMapLinearEquiv (a.compLinearMap b)
  exact ModuleCat.ofHom (X := ModuleCat.of Γ(X,U.unop) (⋀[Γ(X,U.unop)]^n Γ(M,U.unop))) (Y := N) c

theorem wedgeRes_apply {U V : X.Opensᵒᵖ} (f : U ⟶ V) (v : Fin n → Γ(M,U.unop)) :
    wedgeRes M n f (ιMulti Γ(X,U.unop) n v) =
      ιMulti Γ(X,V.unop) n (M := Γ(M,V.unop)) (fun i => M.presheaf.map f (v i)) := by
  unfold wedgeRes
  apply alternatingMapLinearEquiv_apply_ιMulti

def rawWedge : PresheafOfModulesOfCommRing X.presheaf where
  obj U := ModuleCat.of Γ(X,U.unop) (⋀[Γ(X,U.unop)]^n Γ(M,U.unop))
  map f := wedgeRes M n f
  map_id U := by
    ext : 1
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change wedgeRes M n (𝟙 U) (ιMulti _ n v) = ιMulti Γ(X,U.unop) n v
    rw [wedgeRes_apply, M.presheaf.map_id]
    rfl
  map_comp {U V W} f g := by
    ext : 1
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change wedgeRes M n (f ≫ g) (ιMulti _ n v) = wedgeRes M n g (wedgeRes M n f (ιMulti _ n v))
    rw [wedgeRes_apply,wedgeRes_apply,wedgeRes_apply,M.presheaf.map_comp]
    rfl

def wedgeSheaf : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (rawWedge M n)

abbrev wedgeUnit := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (rawWedge M n)

def wedgeSections : AlternatingSections M (wedgeSheaf M n) n where
  value U := (show (⋀[Γ(X,U)]^n Γ(M,U)) →ₗ[Γ(X,U)] Γ(wedgeSheaf M n,U) from
    ((wedgeUnit M n).app (op U)).hom).compAlternatingMap (ιMulti _ _)
  restrict {U V} i v := by
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((wedgeUnit M n).naturality i.op)) (ιMulti Γ(X,U) n v)
    exact e.symm.trans (congrArg (fun z => (wedgeUnit M n).app (op V) z)
      (wedgeRes_apply M n i.op v))

def wedgeDesc {N : X.Modules} (b : AlternatingSections M N n) : rawWedge M n ⟶ N.val where
  app U := ModuleCat.ofHom (alternatingMapLinearEquiv (b.value U.unop))
  naturality {U V} f := by

    ext : 1
    apply exteriorPower.linearMap_ext (R := Γ(X,U.unop)) (M := Γ(M,U.unop))
    apply AlternatingMap.ext
    intro v
    change alternatingMapLinearEquiv (b.value V.unop) (wedgeRes M n f (ιMulti _ n v)) =
      N.presheaf.map f (alternatingMapLinearEquiv (b.value U.unop) (ιMulti _ n v))
    rw [wedgeRes_apply,alternatingMapLinearEquiv_apply_ιMulti,alternatingMapLinearEquiv_apply_ιMulti]
    exact (b.restrict f.unop v).symm

theorem wedgeUniversal (N : X.Modules) (b : AlternatingSections M N n) :
    ∃! h : wedgeSheaf M n ⟶ N, ∀ U v, h.app U ((wedgeSections M n).value U v) = b.value U v := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let e := A.homEquiv (rawWedge M n) N
  have iff (h : wedgeSheaf M n ⟶ N) :
      (∀ U v, h.app U ((wedgeSections M n).value U v) = b.value U v) ↔
      e h = wedgeDesc M n b := by
    change _ ↔ A.homEquiv _ _ h = _
    rw [Adjunction.homEquiv_unit]
    constructor
    · intro hv
      apply PresheafOfModules.hom_ext
      intro U

      ext : 1
      apply exteriorPower.linearMap_ext (R := Γ(X,U.unop)) (M := Γ(M,U.unop))
      apply AlternatingMap.ext
      intro v
      exact (hv U.unop v).trans (alternatingMapLinearEquiv_apply_ιMulti (b.value U.unop) v).symm
    · intro he U v
      have eq := congrArg (fun l => (PresheafOfModules.Hom.app l (op U)).hom) he
      exact (DFunLike.congr_fun eq (ιMulti Γ(X,U) n v)).trans
        (alternatingMapLinearEquiv_apply_ιMulti (b.value U) v)
  refine ⟨e.symm (wedgeDesc M n b), (iff _).mpr (e.apply_symm_apply _), ?_⟩
  intro h hh
  exact e.injective (((iff h).mp hh).trans (e.apply_symm_apply _).symm)

end
end Q473Plus.Effect.Payload
