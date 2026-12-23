import s04_1240_1_relative_operation_glue
import s04_1240_1_binary_change_compat
import s04_1240_1_unit_section_glue
import s04_1240_1_inverse_morphism_glue
import s04_1240_1_group_identities_local

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
noncomputable section
namespace Q473.LocalLaws1240
open Q473.RelativeOperation1240

variable {A S B T : Scheme.{u}} (p : A ⟶ S) (j : B ⟶ S) (b : T ⟶ B)

def chartEquiv : Pt (q p j) b ≃ Pt p (b ≫ j) where
  toFun x := ⟨x.val ≫ pullback.fst p j, by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z => z ≫ j) x.property⟩
  invFun y := ⟨pullback.lift y.val b y.property, pullback.lift_snd _ _ _⟩
  left_inv x := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd (x.val ≫ pullback.fst p j) b (by rw [Category.assoc, pullback.condition, ← Category.assoc]; exact congrArg (fun z => z ≫ j) x.property)).trans x.property.symm
  right_inv y := Subtype.ext (pullback.lift_fst _ _ _)

structure ChartRestriction (D : Ops p) (C : Ops (q p j)) : Prop where
  mult : binaryChange p j D.M D.hM = C.M
  unit : j ≫ D.e = C.e ≫ pullback.fst p j
  inverse : pullback.fst p j ≫ D.i = C.i ≫ pullback.fst p j

variable {p j} {D : Ops p} {C : Ops (q p j)}

theorem chartMul (h : ChartRestriction p j D C) (x y : Pt (q p j) b) :
    chartEquiv p j b (mul C x y) =
      mul D (chartEquiv p j b x) (chartEquiv p j b y) := by
  let L := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have hL : L ≫ forgetPair p j =
      pullback.lift (chartEquiv p j b x).val (chartEquiv p j b y).val
        ((chartEquiv p j b x).property.trans (chartEquiv p j b y).property.symm) := by
    apply pullback.hom_ext
    · simp only [L, forgetPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      <;> rfl
    · simp only [L, forgetPair, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      <;> rfl
  apply Subtype.ext
  change (L ≫ C.M) ≫ pullback.fst p j =
    pullback.lift (chartEquiv p j b x).val (chartEquiv p j b y).val
      ((chartEquiv p j b x).property.trans (chartEquiv p j b y).property.symm) ≫ D.M
  rw [Category.assoc, ← h.mult, binaryChange_fst, ← Category.assoc, hL]

theorem chartUnit (h : ChartRestriction p j D C) :
    chartEquiv p j b (unitPt C b) = unitPt D (b ≫ j) := by
  apply Subtype.ext
  change (b ≫ C.e) ≫ pullback.fst p j = (b ≫ j) ≫ D.e
  rw [Category.assoc, Category.assoc, h.unit]

theorem chartInv (h : ChartRestriction p j D C) (x : Pt (q p j) b) :
    chartEquiv p j b (invPt C x) = invPt D (chartEquiv p j b x) := by
  apply Subtype.ext
  change (x.val ≫ C.i) ≫ pullback.fst p j = (x.val ≫ pullback.fst p j) ≫ D.i
  rw [Category.assoc, Category.assoc, h.inverse]

theorem chartLaws (h : ChartRestriction p j D C) (l : Laws C b) :
    Laws D (b ≫ j) := by
  have sur := (chartEquiv p j b).surjective
  constructor
  · intro x y z
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    obtain ⟨z,rfl⟩ := sur z
    simpa only [chartMul b h] using congrArg (chartEquiv p j b) (l.assoc x y z)
  · intro x y
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    simpa only [chartMul b h] using congrArg (chartEquiv p j b) (l.comm x y)
  · intro x
    obtain ⟨x,rfl⟩ := sur x
    simpa only [chartMul b h, chartUnit b h] using congrArg (chartEquiv p j b) (l.left_unit x)
  · intro x
    obtain ⟨x,rfl⟩ := sur x
    simpa only [chartMul b h, chartUnit b h, chartInv b h] using
      congrArg (chartEquiv p j b) (l.left_inv x)

set_option backward.isDefEq.respectTransparency false in
theorem glueChartLaws (p : A ⟶ S) (U : Scheme.OpenCover.{v} S)
    (F : ∀ i : U.I₀, Ops (q p (U.f i)))
    (localLaws : ∀ i (X : Scheme.{u}) (b : X ⟶ U.X i), Laws (F i) b)
    (hm : ∀ i k, pullback.fst ((U.pullback₁ (base p)).f i)
        ((U.pullback₁ (base p)).f k) ≫ piece p U (fun a => (F a).M) i =
      pullback.snd _ _ ≫ piece p U (fun a => (F a).M) k)
    (he : ∀ i k, pullback.fst (U.f i) (U.f k) ≫ (F i).e ≫ pullback.fst p (U.f i) =
      pullback.snd (U.f i) (U.f k) ≫ (F k).e ≫ pullback.fst p (U.f k))
    (hi : ∀ i k, pullback.fst (pullback.fst p (U.f i)) (pullback.fst p (U.f k)) ≫
        (F i).i ≫ pullback.fst p (U.f i) =
      pullback.snd (pullback.fst p (U.f i)) (pullback.fst p (U.f k)) ≫
        (F k).i ≫ pullback.fst p (U.f k)) :
    ∃ D : Ops p, (∀ i, ChartRestriction p (U.f i) D (F i)) ∧
      ∀ (X : Scheme.{u}) (t : X ⟶ S), Laws D t := by
  obtain ⟨M,hM,rM⟩ := binaryChange_glue p U (fun i => (F i).M) (fun i => (F i).hM) hm
  obtain ⟨e,⟨eS,re⟩,_⟩ := Q473.UnitSectionGlue.glue p U (fun i => (F i).e)
    (fun i => (F i).he) he
  obtain ⟨a,⟨aS,ra⟩,_⟩ := Q473.S04.InverseGlue.glue p U (fun i => (F i).i)
    (fun i => (F i).hi) hi
  let D : Ops p := ⟨M,e,a,hM,eS,aS⟩
  have hres (i : U.I₀) : ChartRestriction p (U.f i) D (F i) := by
    constructor
    · apply (cancel_epi (comparison p (U.f i)).hom).mp
      exact congrArg (fun z => (comparison p (U.f i)).hom ≫ z) (rM i)
    · have h := congrArg (fun z => z ≫ pullback.fst p (U.f i)) (re i)
      rw [pullback.lift_fst] at h
      exact h
    · have h := congrArg (fun z => z ≫ pullback.fst p (U.f i)) (ra i)
      rw [pullback.lift_fst] at h
      exact h
  refine ⟨D,hres,?_⟩
  intro X t
  refine descend D U ?_ t
  intro i Y s b hs
  subst s
  exact chartLaws b (hres i) (localLaws i Y b)

end Q473.LocalLaws1240
