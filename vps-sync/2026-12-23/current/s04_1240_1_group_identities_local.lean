import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
noncomputable section
namespace Q473.LocalLaws1240

variable {A S T B : Scheme.{u}} (p : A ⟶ S)

structure Ops where
  M : pullback p p ⟶ A
  e : S ⟶ A
  i : A ⟶ A
  hM : M ≫ p = pullback.fst p p ≫ p
  he : e ≫ p = 𝟙 S
  hi : i ≫ p = p

abbrev Pt (t : T ⟶ S) := {x : T ⟶ A // x ≫ p = t}

variable {p} (D : Ops p) {t : T ⟶ S}

def mul (x y : Pt p t) : Pt p t :=
  ⟨pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ D.M,
    by rw [Category.assoc, D.hM, pullback.lift_fst_assoc, x.property]⟩

def unitPt (t : T ⟶ S) : Pt p t :=
  ⟨t ≫ D.e, by rw [Category.assoc, D.he, Category.comp_id]⟩

def invPt (x : Pt p t) : Pt p t :=
  ⟨x.val ≫ D.i, by rw [Category.assoc, D.hi, x.property]⟩

def res (f : B ⟶ T) (x : Pt p t) : Pt p (f ≫ t) :=
  ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩

theorem res_mul (f : B ⟶ T) (x y : Pt p t) :
    res f (mul D x y) = mul D (res f x) (res f y) := by
  apply Subtype.ext
  have hxy : (f ≫ x.val) ≫ p = (f ≫ y.val) ≫ p := by
    rw [Category.assoc, Category.assoc, x.property, y.property]
  change f ≫ pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ D.M =
    pullback.lift (f ≫ x.val) (f ≫ y.val) hxy ≫ D.M
  rw [← Category.assoc]
  apply congrArg (fun z => z ≫ D.M)
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

theorem res_unit (f : B ⟶ T) :
    res f (unitPt D t) = unitPt D (f ≫ t) := by
  exact Subtype.ext (Category.assoc f t D.e).symm

theorem res_inv (f : B ⟶ T) (x : Pt p t) :
    res f (invPt D x) = invPt D (res f x) := by
  exact Subtype.ext (Category.assoc f x.val D.i).symm

structure Laws (t : T ⟶ S) : Prop where
  assoc : ∀ x y z : Pt p t, mul D (mul D x y) z = mul D x (mul D y z)
  comm : ∀ x y : Pt p t, mul D x y = mul D y x
  left_unit : ∀ x : Pt p t, mul D (unitPt D t) x = x
  left_inv : ∀ x : Pt p t, mul D (invPt D x) x = unitPt D t

-- A test scheme over a chart is given by a factorization of its map to S.
-- Its points in A over S are precisely the points of the base change over the chart.
set_option backward.isDefEq.respectTransparency false in
theorem descend (U : Scheme.OpenCover.{v} S)
    (hl : ∀ (j : U.I₀) (X : Scheme.{u}) (s : X ⟶ S) (b : X ⟶ U.X j),
      s = b ≫ U.f j → Laws D s) (t : T ⟶ S) : Laws D t := by
  let V := U.pullback₁ t
  have loc (j : U.I₀) : Laws D (V.f j ≫ t) :=
    hl j (V.X j) (V.f j ≫ t) (pullback.snd t (U.f j))
      (pullback.condition (f := t) (g := U.f j))
  have extPt {x y : Pt p t} (h : ∀ j : U.I₀, res (V.f j) x = res (V.f j) y) :
      x = y := by
    apply Subtype.ext
    apply V.hom_ext
    intro j
    exact congrArg Subtype.val (h j)
  constructor
  · intro x y z
    apply extPt
    intro j
    simp only [res_mul]
    exact (loc j).assoc _ _ _
  · intro x y
    apply extPt
    intro j
    simp only [res_mul]
    exact (loc j).comm _ _
  · intro x
    apply extPt
    intro j
    simp only [res_mul, res_unit]
    exact (loc j).left_unit _
  · intro x
    apply extPt
    intro j
    simp only [res_mul, res_unit, res_inv]
    exact (loc j).left_inv _

end Q473.LocalLaws1240
