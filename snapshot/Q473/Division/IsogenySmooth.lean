import Q473.Division.SmoothSurjection
import Q473.Division.SimpleDimension
import Q473.Division.SimpleImage
import Q473.DepthBridge.ChangeEnds
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

namespace IsogenyBaseChange

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
    {s : Spec (.of L) ⟶ Spec (.of K)} (P : PullbackModel A s) (Q : PullbackModel B s)

/-- The projection from a representing model is evaluation at its identity section. -/
def projection : P.variety.obj.left ⟶ A.obj.left :=
  (show (Over.map s).obj P.variety.obj ⟶ A.obj from P.eval _ (𝟙 P.variety.obj)).left

theorem eval_left {T : Over (Spec (.of L))} (x : T ⟶ P.variety.obj) :
    (show (Over.map s).obj T ⟶ A.obj from P.eval T x).left = x.left ≫ projection P := by
  have h := P.natural x (𝟙 P.variety.obj)
  have hx : P.variety.restrict x (𝟙 P.variety.obj) = x := Category.comp_id x
  rw [hx] at h
  exact congrArg (fun y : (Over.map s).obj T ⟶ A.obj => y.left) h

theorem projection_pullback :
    IsPullback P.variety.obj.hom (projection P) s A.obj.hom := by
  refine IsPullback.mk' ?_ ?_ ?_
  · exact (show (Over.map s).obj P.variety.obj ⟶ A.obj from
      P.eval _ (𝟙 P.variety.obj)).w.symm
  · intro T x y h₁ h₂
    let U := Over.mk (x ≫ P.variety.obj.hom)
    let a : U ⟶ P.variety.obj := Over.homMk x rfl
    let b : U ⟶ P.variety.obj := Over.homMk y h₁.symm
    have hab : (show (Over.map s).obj U ⟶ A.obj from P.eval U a) =
        (show (Over.map s).obj U ⟶ A.obj from P.eval U b) := by
      ext1
      exact (eval_left P a).trans (h₂.trans (eval_left P b).symm)
    have e : a = b := (P.eval U).injective hab
    exact congrArg (fun z : U ⟶ P.variety.obj => z.left) e
  · intro T a b h
    let U := Over.mk a
    let y : (Over.map s).obj U ⟶ A.obj := Over.homMk b h.symm
    obtain ⟨x, hx⟩ := (P.eval U).surjective y
    let z : U ⟶ P.variety.obj := x
    exact ⟨z.left, z.w, (eval_left P z).symm.trans
      (congrArg (fun t : (Over.map s).obj U ⟶ A.obj => t.left) hx)⟩

def liftMap (f : GroundMap A B) : GroundMap P.variety Q.variety where
  app T := (Q.eval T).symm.toAddMonoidHom.comp
    ((f.app ((Over.map s).obj T)).comp (P.eval T).toAddMonoidHom)
  natural := by
    intro S T v x
    apply (Q.eval S).injective
    change Q.eval S ((Q.eval S).symm (f.app _ (P.eval S (P.variety.restrict v x)))) =
      Q.eval S (Q.variety.restrict v ((Q.eval T).symm (f.app _ (P.eval T x))))
    rw [AddEquiv.apply_symm_apply, P.natural, Q.natural, AddEquiv.apply_symm_apply, f.natural]

theorem liftMap_eval (f : GroundMap A B) (T : Over (Spec (.of L))) (x : P.variety.sections T) :
    Q.eval T ((liftMap P Q f).app T x) = f.app _ (P.eval T x) :=
  AddEquiv.apply_symm_apply _ _

theorem liftMap_pullback (f : GroundMap A B) :
    IsPullback (isogenyMap (liftMap P Q f)).left (projection P) (projection Q)
      (isogenyMap f).left := by
  refine IsPullback.of_right ?_ ?_ (projection_pullback Q)
  · rw [(isogenyMap (liftMap P Q f)).w, (isogenyMap f).w]
    exact projection_pullback P
  · have h := liftMap_eval P Q f P.variety.obj (𝟙 P.variety.obj)
    rw [isogenyMap_app f] at h
    exact (eval_left Q (isogenyMap (liftMap P Q f))).symm.trans
      (congrArg (fun t : (Over.map s).obj P.variety.obj ⟶ B.obj => t.left) h)

end IsogenyBaseChange

open IsogenyBaseChange

variable {K : Type} [Field K] {A B : AbelianVariety K}

private theorem liftMap_surjective (P : PullbackModel A (geometricSpec K).hom)
    (Q : PullbackModel B (geometricSpec K).hom) (f : GroundMap A B)
    (hs : Function.Surjective f.pts) :
    Function.Surjective ((liftMap P Q f).app (CMBasePoint (AlgebraicClosure K))) := by
  let T := CMBasePoint (AlgebraicClosure K)
  let base : geometricSpec K ≅ (Over.map (geometricSpec K).hom).obj T :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 (Spec (.of (AlgebraicClosure K))) ≫ 𝟙 _ ≫ (geometricSpec K).hom =
        (geometricSpec K).hom
      rw [Category.id_comp, Category.id_comp])
  intro y
  obtain ⟨a, ha⟩ := hs (B.restrict base.hom (Q.eval T y))
  obtain ⟨x, hx⟩ := ((P.eval T).trans (PullbackModel.alongIso A base)).surjective a
  refine ⟨x, ((Q.eval T).trans (PullbackModel.alongIso B base)).injective ?_⟩
  change B.restrict base.hom (Q.eval T ((liftMap P Q f).app T x)) = B.restrict base.hom (Q.eval T y)
  change A.restrict base.hom (P.eval T x) = a at hx
  rw [liftMap_eval, ← f.natural, hx]
  exact ha

/-- A homomorphism surjective on geometric points is a smooth surjection.
Descend both properties along the projection from the algebraic closure. -/
theorem smooth_surjective_of_pts [NumberField K] (f : GroundMap A B)
    (hs : Function.Surjective f.pts) :
    Surjective (isogenyMap f).left ∧ Smooth (isogenyMap f).left := by
  let s : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) := (geometricSpec K).hom
  obtain ⟨P⟩ := exists_pullback_model A s
  obtain ⟨Q⟩ := exists_pullback_model B s
  have : IrreducibleSpace P.variety.obj.left := abelian_irreducible P.variety
  have : IrreducibleSpace Q.variety.obj.left := abelian_irreducible Q.variety
  have hsurj : Surjective (isogenyMap (liftMap P Q f)).left :=
    surjective_of_points _ (liftMap_surjective P Q f hs)
  have hsm := smooth_surjective_map (liftMap P Q f)
  have hbase : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) s := by
    refine ⟨⟨?_, inferInstance⟩, inferInstance⟩
    exact ⟨fun y => ⟨IsLocalRing.closedPoint (AlgebraicClosure K),
      Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have hproj : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      (projection Q) := MorphismProperty.of_isPullback (projection_pullback Q) hbase
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (liftMap_pullback P Q f) hproj hsurj,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (liftMap_pullback P Q f) hproj hsm⟩

end Q473.Division
