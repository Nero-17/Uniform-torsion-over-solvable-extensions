import s04_1240_1_overlap_test_relation
import s04_1240_1_chart_laws_transport
import s04_1240_1_ops_iso_conjugation
import s04_1240_1_transition_inverse
import s04_1240_1_glued_local_properties

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473.RelativeOperation1240 Q473.LocalLaws1240
universe u
noncomputable section
namespace Q473.Descent1240
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S A T B C : Scheme.{u}} {p : A ⟶ S} {j : B ⟶ S} {k : C ⟶ S}

def proj {b : T ⟶ B} (x : Pt (q p j) b) := x.val ≫ pullback.fst p j

def Compatible (F : Ops (q p j)) (G : Ops (q p k)) (b : T ⟶ B) (c : T ⟶ C) : Prop :=
  (proj (unitPt F b) = proj (unitPt G c)) ∧
  (∀ (x : Pt (q p j) b) (y : Pt (q p k) c), proj x = proj y →
    proj (invPt F x) = proj (invPt G y)) ∧
  ∀ (x z : Pt (q p j) b) (y w : Pt (q p k) c), proj x = proj y → proj z = proj w →
    proj (mul F x z) = proj (mul G y w)

private theorem transport {X Y : Scheme.{u}} {r : X ⟶ B} {s : Y ⟶ C}
    (e : X ≅ pullback p j) (f : Y ≅ pullback p k)
    (he : e.hom ≫ q p j = r) (hf : f.hom ≫ q p k = s)
    (F : Ops r) (G : Ops s) (b : T ⟶ B) (c : T ⟶ C)
    (l : Laws F b) (m : Laws G c) (τ : Pt r b → Pt s c)
    (hm : ∀ x y, τ (mul F x y) = mul G (τ x) (τ y))
    (hu : τ (unitPt F b) = unitPt G c)
    (rel : ∀ x y, proj (Conj.points e he b x) = proj (Conj.points f hf c y) ↔ τ x = y) :
    Compatible (Conj.conjugate e he F) (Conj.conjugate f hf G) b c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Conj.onUnit, Conj.onUnit]
    exact (rel _ _).mpr hu
  · intro x y
    obtain ⟨x,rfl⟩ := (Conj.points e he b).surjective x
    obtain ⟨y,rfl⟩ := (Conj.points f hf c).surjective y
    intro h
    rw [Conj.onInv, Conj.onInv]
    apply (rel _ _).mpr
    rw [transition_inverse1240 l m τ hm hu x, (rel x y).mp h]
  · intro x z y w
    obtain ⟨x,rfl⟩ := (Conj.points e he b).surjective x
    obtain ⟨z,rfl⟩ := (Conj.points e he b).surjective z
    obtain ⟨y,rfl⟩ := (Conj.points f hf c).surjective y
    obtain ⟨w,rfl⟩ := (Conj.points f hf c).surjective w
    intro h h'
    rw [Conj.onMul, Conj.onMul]
    apply (rel _ _).mpr
    rw [hm, (rel x y).mp h, (rel z w).mp h']

private def firstPoint (p : A ⟶ S) (j : B ⟶ S) (a : T ⟶ pullback (base p) j) :
    Pt (q p j) (a ≫ pullback.snd (base p) j) :=
  ⟨a ≫ left p j, by simp [left, q]⟩

private def secondPoint (p : A ⟶ S) (j : B ⟶ S) (a : T ⟶ pullback (base p) j) :
    Pt (q p j) (a ≫ pullback.snd (base p) j) :=
  ⟨a ≫ right p j, by simp [right, q]⟩

private theorem projectMul (F : Ops (q p j)) (a : T ⟶ pullback (base p) j) :
    proj (mul F (firstPoint p j a) (secondPoint p j a)) =
      a ≫ (comparison p j).hom ≫ F.M ≫ pullback.fst p j := by
  have h : pullback.lift (firstPoint p j a).val (secondPoint p j a).val
      ((firstPoint p j a).property.trans (secondPoint p j a).property.symm) =
      a ≫ (comparison p j).hom := by
    apply pullback.hom_ext <;> simp [firstPoint, secondPoint, comparison, localize]
  simp only [proj, mul, h, Category.assoc]

private theorem assemble (p : A ⟶ S) (U : Scheme.OpenCover.{u} S)
    (F : ∀ i : U.I₀, Ops (q p (U.f i)))
    (L : ∀ i (X : Scheme.{u}) (b : X ⟶ U.X i), Laws (F i) b)
    (H : ∀ i k (X : Scheme.{u}) (b : X ⟶ U.X i) (c : X ⟶ U.X k),
      b ≫ U.f i = c ≫ U.f k → Compatible (F i) (F k) b c) :
    ∃! G : Ops p, (∀ i, ChartRestriction p (U.f i) G (F i)) ∧
      ∀ (X : Scheme.{u}) (t : X ⟶ S), Laws G t := by
  have hm : ∀ i k, pullback.fst ((U.pullback₁ (base p)).f i)
        ((U.pullback₁ (base p)).f k) ≫ piece p U (fun a => (F a).M) i =
      pullback.snd _ _ ≫ piece p U (fun a => (F a).M) k := by
    intro i k
    let a := pullback.fst (pullback.fst (base p) (U.f i)) (pullback.fst (base p) (U.f k))
    let d := pullback.snd (pullback.fst (base p) (U.f i)) (pullback.fst (base p) (U.f k))
    have h : a ≫ pullback.fst (base p) (U.f i) = d ≫ pullback.fst (base p) (U.f k) :=
      pullback.condition
    have hb : (a ≫ pullback.snd (base p) (U.f i)) ≫ U.f i =
        (d ≫ pullback.snd (base p) (U.f k)) ≫ U.f k := by
      simp only [Category.assoc, ← pullback.condition (f := base p)]
      rw [← Category.assoc, h, Category.assoc]
    have hx := (H i k _ _ _ hb).2.2 (firstPoint p _ a) (secondPoint p _ a)
      (firstPoint p _ d) (secondPoint p _ d)
    have hx' : proj (firstPoint p _ a) = proj (firstPoint p _ d) := by
      simp only [proj, firstPoint, left, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, h, Category.assoc]
    have hz : proj (secondPoint p _ a) = proj (secondPoint p _ d) := by
      simp only [proj, secondPoint, right, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, h, Category.assoc]
    exact (projectMul (F i) a).symm.trans ((hx hx' hz).trans (projectMul (F k) d))
  have he : ∀ i k, pullback.fst (U.f i) (U.f k) ≫ (F i).e ≫ pullback.fst p (U.f i) =
      pullback.snd (U.f i) (U.f k) ≫ (F k).e ≫ pullback.fst p (U.f k) := by
    intro i k
    simpa only [proj, unitPt, Category.assoc] using
      (H i k _ (pullback.fst (U.f i) (U.f k)) (pullback.snd _ _) pullback.condition).1
  have hi : ∀ i k, pullback.fst (pullback.fst p (U.f i)) (pullback.fst p (U.f k)) ≫
        (F i).i ≫ pullback.fst p (U.f i) =
      pullback.snd (pullback.fst p (U.f i)) (pullback.fst p (U.f k)) ≫
        (F k).i ≫ pullback.fst p (U.f k) := by
    intro i k
    let a := pullback.fst (pullback.fst p (U.f i)) (pullback.fst p (U.f k))
    let d := pullback.snd (pullback.fst p (U.f i)) (pullback.fst p (U.f k))
    have h : a ≫ pullback.fst p (U.f i) = d ≫ pullback.fst p (U.f k) := pullback.condition
    have hb : (a ≫ q p (U.f i)) ≫ U.f i = (d ≫ q p (U.f k)) ≫ U.f k := by
      simp only [q, Category.assoc, ← pullback.condition (f := p)]
      rw [← Category.assoc, h, Category.assoc]
    simpa only [proj, invPt, Category.assoc, a, d] using
      (H i k _ _ _ hb).2.1 ⟨a,rfl⟩ ⟨d,rfl⟩ h
  obtain ⟨G, hr, hl⟩ := glueChartLaws p U F L hm he hi
  refine ⟨G, ⟨hr, hl⟩, ?_⟩
  rintro N ⟨hn, _⟩
  have eqM : N.M = G.M := by
    have aux (R : Ops p) (h : ∀ i, ChartRestriction p (U.f i) R (F i)) :
        R.M ≫ p = base p ∧ ∀ i, forgetPair p (U.f i) ≫ R.M =
          (F i).M ≫ pullback.fst p (U.f i) := by
      refine ⟨R.hM, fun i => ?_⟩
      rw [← (h i).mult, binaryChange_fst]
    exact (Q473.RelativeOperation1240.glue p U (fun i => (F i).M)
      (fun i => (F i).hM) hm).unique (aux N hn) (aux G hr)
  have eqE : N.e = G.e := by
    apply U.hom_ext
    intro i
    exact (hn i).unit.trans (hr i).unit.symm
  have eqI : N.i = G.i := by
    apply (U.pullback₁ p).hom_ext
    intro i
    exact (hn i).inverse.trans (hr i).inverse.symm
  cases N
  cases G
  simp only at eqM eqE eqI
  subst_vars
  rfl

variable (U : Scheme.OpenCover.{u} S) (D : Scheme.GlueData.{u}) (idx : D.J ≃ U.I₀)
  (r : ∀ i, D.U i ⟶ U.X (idx i))
  (overlap : ∀ i j, IsPullback (D.f i j) (D.t i j ≫ D.f j i ≫ r j)
    (r i ≫ U.f (idx i)) (U.f (idx j)))

def movePoint (i j : D.J) (b : T ⟶ U.X (idx i)) (c : T ⟶ U.X (idx j))
    (h : b ≫ U.f (idx i) = c ≫ U.f (idx j)) (x : Pt (r i) b) : Pt (r j) c := by
  have hb : x.val ≫ r i ≫ U.f (idx i) = c ≫ U.f (idx j) := by
    rw [← Category.assoc, x.property, h]
  exact ⟨(overlap i j).lift x.val c hb ≫ D.t i j ≫ D.f j i,
    by simp only [Category.assoc]; exact (overlap i j).lift_snd _ _ _⟩

theorem pair_b (E : ∀ i, Ops (r i))
    (laws : ∀ i (X : Scheme.{u}) (b : X ⟶ U.X (idx i)), Laws (E i) b)
    (preserve : ∀ (i j : D.J) (X : Scheme.{u}) (b : X ⟶ U.X (idx i))
      (c : X ⟶ U.X (idx j)) (h : b ≫ U.f (idx i) = c ≫ U.f (idx j)),
      let τ := movePoint U D idx r overlap i j b c h
      (∀ x y, τ (mul (E i) x y) = mul (E j) (τ x) (τ y)) ∧
      τ (unitPt (E i) b) = unitPt (E j) c)
    (proper : ∀ i, IsProper (r i)) (smooth : ∀ i, Smooth (r i))
    (connected : ∀ i, GeometricallyConnected (r i)) :
    ∃ (A : Scheme.{u}) (p : A ⟶ S)
      (e : ∀ i, D.U i ≅ pullback p (U.f (idx i)))
      (secondMap : ∀ i, (e i).hom ≫ q p (U.f (idx i)) = r i),
      (∀ i j, D.t i j ≫ D.f j i ≫ (e j).hom ≫ pullback.fst p (U.f (idx j)) =
        D.f i j ≫ (e i).hom ≫ pullback.fst p (U.f (idx i))) ∧
      (IsProper p ∧ Smooth p ∧ GeometricallyConnected p) ∧
      ∃! G : Ops p, (∀ i, ChartRestriction p (U.f (idx i)) G
        (Conj.conjugate (e i) (secondMap i) (E i))) ∧
        ∀ (X : Scheme.{u}) (t : X ⟶ S), Laws G t := by
  obtain ⟨A, p, e, sec, tr, test⟩ :=
    Q473.SchemeCocycle1240.overlap_test_relation U D idx r overlap
  refine ⟨A, p, e, sec, fun i j => (tr i j _).mpr rfl, ?_, ?_⟩
  · apply Q473Glued1240.global_properties p U
    · intro a
      obtain ⟨i, rfl⟩ := idx.surjective a
      rw [← Conj.back (e i) (sec i)]
      haveI := proper i
      infer_instance
    · intro a
      obtain ⟨i, rfl⟩ := idx.surjective a
      rw [← Conj.back (e i) (sec i)]
      haveI := smooth i
      infer_instance
    · intro a
      obtain ⟨i, rfl⟩ := idx.surjective a
      rw [← Conj.back (e i) (sec i)]
      exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
        (e i).inv (r i)).mpr (connected i)
  let F := Equiv.piCongrLeft (fun a => Ops (q p (U.f a))) idx
    (fun i => Conj.conjugate (e i) (sec i) (E i))
  have hF (i : D.J) : F (idx i) = Conj.conjugate (e i) (sec i) (E i) :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  have localLaws : ∀ a (X : Scheme.{u}) (b : X ⟶ U.X a), Laws (F a) b := by
    intro a
    obtain ⟨i,rfl⟩ := idx.surjective a
    intro X b
    rw [hF]
    exact Conj.laws (e i) (sec i) (E i) (laws i X b)
  have compat : ∀ a d (X : Scheme.{u}) (b : X ⟶ U.X a) (c : X ⟶ U.X d),
      b ≫ U.f a = c ≫ U.f d → Compatible (F a) (F d) b c := by
    intro a d
    obtain ⟨i,rfl⟩ := idx.surjective a
    obtain ⟨j,rfl⟩ := idx.surjective d
    intro X b c h
    rw [hF i, hF j]
    let τ := movePoint U D idx r overlap i j b c h
    obtain ⟨hm, hu⟩ := preserve i j X b c h
    refine transport (e i) (e j) (sec i) (sec j) (E i) (E j) b c
      (laws i X b) (laws j X c) τ hm hu ?_
    intro x y
    have hb : x.val ≫ r i ≫ U.f (idx i) = c ≫ U.f (idx j) := by
      rw [← Category.assoc, x.property, h]
    have hxy : x.val ≫ r i ≫ U.f (idx i) = y.val ≫ r j ≫ U.f (idx j) := by
      rw [hb, ← Category.assoc y.val, y.property]
    let v := (overlap i j).lift x.val c hb
    have hv : v ≫ D.f i j = x.val := (overlap i j).lift_fst _ _ _
    change (x.val ≫ (e i).hom) ≫ pullback.fst _ _ =
      (y.val ≫ (e j).hom) ≫ pullback.fst _ _ ↔ τ x = y
    rw [Category.assoc, Category.assoc, test X i j x.val y.val hxy]
    constructor
    · rintro ⟨w, ⟨hw, hy⟩, _⟩
      have eq : v = w := (cancel_mono (D.f i j)).mp (hv.trans hw.symm)
      apply Subtype.ext
      change v ≫ D.t i j ≫ D.f j i = y.val
      rw [eq, hy]
    · intro eq
      refine ⟨v, ⟨hv, congrArg Subtype.val eq⟩, ?_⟩
      intro w hw
      exact (cancel_mono (D.f i j)).mp (hw.1.trans hv.symm)
  obtain ⟨G, ⟨hr, hl⟩, unique⟩ := assemble p U F localLaws compat
  refine ⟨G, ⟨fun i => ?_, hl⟩, ?_⟩
  · rw [← hF i]
    exact hr (idx i)
  · rintro N ⟨hn, nl⟩
    apply unique N
    refine ⟨?_, nl⟩
    intro a
    obtain ⟨i,rfl⟩ := idx.surjective a
    rw [hF i]
    exact hn i

end Q473.Descent1240
