import s10_2435_frame_restriction_bridge
import s10_2435_dense_restriction
import s10_2435_frame_naturality

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace Q473.CE74.UnitExtension2435
open Restricted2435
universe u

private def times {R : Type u} [CommRing R] (z : Rˣ) : R ≃ₗ[R] R where
  toFun x := (z : R) * x
  invFun x := (↑(z⁻¹) : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _
  map_smul' a x := by simp only [RingHom.id_apply, smul_eq_mul]; exact mul_left_comm _ _ _

private theorem by_one {R P Q : Type u} [Ring R] [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] (l : P ≃ₗ[R] R) (f g : P ≃ₗ[R] Q)
    (x : P) (hx : l x = 1) (h : f x = g x) (y : P) : f y = g y := by
  have e : l y • x = y := l.injective (by rw [map_smul, hx, smul_eq_mul, mul_one])
  calc
    f y = f (l y • x) := congrArg f e.symm
    _ = g (l y • x) := by rw [map_smul, map_smul, h]
    _ = g y := congrArg g e

variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
  {M N : SheafOfModules.{u} X.ringCatSheaf}

set_option backward.isDefEq.respectTransparency false in
def onD {D : X.Opens} (φ : M.over D ≅ N.over D) (V : X.Opens) (a : V ≤ D) :
    sec M V ≃ₗ[X.ringCatSheaf.obj.obj (op V)] sec N V :=
  ((SheafOfModules.evaluation (X.ringCatSheaf.over D)
    (op (Over.mk (homOfLE a)))).mapIso φ).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
theorem onD_nat {D : X.Opens} (φ : M.over D ≅ N.over D)
    {V W : X.Opens} (a : V ≤ D) (b : W ≤ V) (x : sec M V) :
    res N b (onD (M := M) (N := N) φ V a x) = onD (M := M) (N := N) φ W (b.trans a) (res M b x) := by
  let f : Over.mk (homOfLE (b.trans a)) ⟶ Over.mk (homOfLE a) :=
    Over.homMk (homOfLE b) (Subsingleton.elim _ _)
  exact (PresheafOfModules.naturality_apply φ.hom.val f.op x).symm

def unitAt (z : ∀ i, Γ(X, U i)ˣ) (i : I) (V : X.Opens) (a : V ≤ U i) : Γ(X,V)ˣ :=
  Units.map (X.presheaf.map (homOfLE a).op).hom.toMonoidHom (z i)

theorem unit_nat (z : ∀ i, Γ(X, U i)ˣ) (i : I) {V W : X.Opens}
    (a : V ≤ U i) (b : W ≤ V) :
    X.presheaf.map (homOfLE b).op (unitAt z i V a : Γ(X,V)) =
      (unitAt z i W (b.trans a) : Γ(X,W)) := by
  exact congrArg (fun f : X.presheaf.obj (op (U i)) ⟶ X.presheaf.obj (op W) =>
    f (z i : Γ(X,U i))) (X.presheaf.map_comp (homOfLE a).op (homOfLE b).op).symm

set_option backward.isDefEq.respectTransparency false in
theorem extension [IsIntegral X] (A : Trivializations U M) (B : Trivializations U N)
    (z : ∀ i, Γ(X, U i)ˣ) (D : X.Opens) (hd : Dense (D : Set X))
    (φ : M.over D ≅ N.over D)
    (test : ∀ i, coeff B i (U i ⊓ D) inf_le_left
      (onD (M := M) (N := N) φ (U i ⊓ D) inf_le_right ((linearCoeff A i (U i ⊓ D) inf_le_left).symm 1)) =
        (unitAt z i (U i ⊓ D) inf_le_left : Γ(X, U i ⊓ D))) :
    ∃! f : M ≅ N, ∀ i V (a : V ≤ U i) (x : sec M V),
      coeff B i V a (f.hom.val.app (op V) x) =
        (unitAt z i V a : Γ(X,V)) * coeff A i V a x := by
  let mult (i : I) (V : X.Opens) (a : V ≤ U i) :
      (X.ringCatSheaf.obj.obj (op V)) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
        (X.ringCatSheaf.obj.obj (op V)) :=
    times (R := Γ(X,V)) (unitAt z i V a)
  let e (i : I) (V : X.Opens) (a : V ≤ U i) :
      sec M V ≃ₗ[X.ringCatSheaf.obj.obj (op V)] sec N V :=
    ((linearCoeff A i V a).trans (mult i V a)).trans
      (linearCoeff B i V a).symm
  have formula (i : I) (V : X.Opens) (a : V ≤ U i) (x : sec M V) :
      coeff B i V a (e i V a x) = (unitAt z i V a : Γ(X,V)) * coeff A i V a x :=
    (linearCoeff B i V a).apply_symm_apply (mult i V a (linearCoeff A i V a x))
  have natural (i : I) (V W : X.Opens) (a : V ≤ U i) (b : W ≤ V) (x : sec M V) :
      res N b (e i V a x) = e i W (b.trans a) (res M b x) := by
    apply (coeff B i W (b.trans a)).injective
    rw [← nat B i V W a b, formula, formula, ← nat A i V W a b]
    exact ((X.presheaf.map (homOfLE b).op).hom.map_mul _ _).trans
      (congrArg (fun t : Γ(X,W) => t * X.presheaf.map (homOfLE b).op (coeff A i V a x))
        (unit_nat z i a b))
  have agree (i : I) (V : X.Opens) (a : V ≤ U i) (h : V ≤ D) (x : sec M V) :
      e i V a x = onD (M := M) (N := N) φ V h x := by
    let T := U i ⊓ D
    have b : V ≤ T := le_inf a h
    let t : sec M T := (linearCoeff A i T inf_le_left).symm 1
    have ht : coeff A i T inf_le_left t = 1 := (linearCoeff A i T inf_le_left).apply_symm_apply _
    have base : e i T inf_le_left t = onD (M := M) (N := N) φ T inf_le_right t := by
      apply (coeff B i T inf_le_left).injective
      rw [formula, ht, mul_one]
      exact (test i).symm
    have one : coeff A i V a (res M b t) = 1 := by
      rw [← nat A i T V inf_le_left b, ht]
      exact (X.presheaf.map (homOfLE b).op).hom.map_one
    refine by_one (linearCoeff A i V a) (e i V a) (onD (M := M) (N := N) φ V h) (res M b t) one ?_ x
    exact (natural i T V inf_le_left b t).symm.trans
      ((congrArg (res N b) base).trans (onD_nat (M := M) (N := N) φ (inf_le_right : T ≤ D) b t))
  let frames : Dense2435.Frames U N := ⟨B.cover, coeff B, nat B⟩
  let charts := FrameGlue.Charts.ofDense A.cover e natural D
    (Dense2435.faithful frames D hd)
    (fun i j V a b h x => (agree i V a h x).trans (agree j V b h x).symm)
  obtain ⟨f, hf, uniq⟩ := FrameGlue.Charts.unique charts
  refine ⟨f, ?_, ?_⟩
  · intro i V a x
    rw [hf i V a x]
    exact formula i V a x
  · intro g hg
    apply uniq
    intro i V a x
    apply (coeff B i V a).injective
    exact (hg i V a x).trans (formula i V a x).symm

end Q473.CE74.UnitExtension2435
