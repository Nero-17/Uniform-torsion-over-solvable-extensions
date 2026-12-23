import s04_1240_1_group_identities_local

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
noncomputable section
namespace Q473.LocalLaws1240.Conj

variable {X Y B T : Scheme.{u}} {q : X ⟶ B} {r : Y ⟶ B}
  (e : X ≅ Y) (h : e.hom ≫ r = q) (D : Ops q) {b : T ⟶ B}

include h in
lemma back : e.inv ≫ q = r := by
  rw [← h, e.inv_hom_id_assoc]

def pairBack (h : e.hom ≫ r = q) : pullback r r ⟶ pullback q q :=
  pullback.lift (pullback.fst r r ≫ e.inv) (pullback.snd r r ≫ e.inv)
    (by simp only [Category.assoc, back e h, pullback.condition])

def conjugate (h : e.hom ≫ r = q) (D : Ops q) : Ops r where
  M := pairBack e h ≫ D.M ≫ e.hom
  e := D.e ≫ e.hom
  i := e.inv ≫ D.i ≫ e.hom
  hM := by
    rw [Category.assoc, Category.assoc, h, D.hM]
    unfold pairBack
    rw [pullback.lift_fst_assoc, Category.assoc, back e h]
  he := by rw [Category.assoc, h, D.he]
  hi := by rw [Category.assoc, Category.assoc, h, D.hi, back e h]

def points (h : e.hom ≫ r = q) (b : T ⟶ B) : Pt q b ≃ Pt r b where
  toFun x := ⟨x.val ≫ e.hom, by rw [Category.assoc, h, x.property]⟩
  invFun y := ⟨y.val ≫ e.inv, by rw [Category.assoc, back e h, y.property]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

include h in
lemma onMul (x y : Pt q b) :
    mul (conjugate e h D) (points e h b x) (points e h b y) =
      points e h b (mul D x y) := by
  let a := points e h b x
  let c := points e h b y
  let l := pullback.lift a.val c.val (a.property.trans c.property.symm)
  let k := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have hl : l ≫ pairBack e h = k := by
    apply pullback.hom_ext
    · simp [l, k, pairBack, a, points]
    · simp [l, k, pairBack, c, points]
  apply Subtype.ext
  change l ≫ pairBack e h ≫ D.M ≫ e.hom = (k ≫ D.M) ≫ e.hom
  rw [← Category.assoc l, hl, Category.assoc]

include h in
lemma onUnit (b : T ⟶ B) :
    unitPt (conjugate e h D) b = points e h b (unitPt D b) := by
  exact Subtype.ext (Category.assoc b D.e e.hom).symm

include h in
lemma onInv (x : Pt q b) :
    invPt (conjugate e h D) (points e h b x) = points e h b (invPt D x) := by
  apply Subtype.ext
  change (x.val ≫ e.hom) ≫ e.inv ≫ D.i ≫ e.hom = (x.val ≫ D.i) ≫ e.hom
  rw [Category.assoc, e.hom_inv_id_assoc, Category.assoc]

include h in
theorem laws (H : Laws D b) : Laws (conjugate e h D) b := by
  constructor
  · intro x y z
    obtain ⟨x, rfl⟩ := (points e h b).surjective x
    obtain ⟨y, rfl⟩ := (points e h b).surjective y
    obtain ⟨z, rfl⟩ := (points e h b).surjective z
    simp only [onMul, H.assoc]
  · intro x y
    obtain ⟨x, rfl⟩ := (points e h b).surjective x
    obtain ⟨y, rfl⟩ := (points e h b).surjective y
    rw [onMul, onMul, H.comm x y]
  · intro x
    obtain ⟨x, rfl⟩ := (points e h b).surjective x
    rw [onUnit, onMul, H.left_unit]
  · intro x
    obtain ⟨x, rfl⟩ := (points e h b).surjective x
    rw [onInv, onMul, H.left_inv, onUnit]

end Q473.LocalLaws1240.Conj
