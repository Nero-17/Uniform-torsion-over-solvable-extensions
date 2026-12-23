import s04_1240_1_scheme_cocycle_glue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Q473.SchemeCocycle1240

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem overlap_test_relation {S : Scheme.{u}} (U : Scheme.OpenCover.{u} S)
    (D : Scheme.GlueData.{u}) (idx : D.J ≃ U.I₀)
    (q : ∀ i, D.U i ⟶ U.X (idx i))
    (overlap : ∀ i j, IsPullback (D.f i j) (D.t i j ≫ D.f j i ≫ q j)
      (q i ≫ U.f (idx i)) (U.f (idx j))) :
    ∃ (A : Scheme.{u}) (p : A ⟶ S)
      (e : ∀ i, D.U i ≅ pullback p (U.f (idx i))),
      (∀ i, (e i).hom ≫ pullback.snd _ _ = q i) ∧
      (∀ i j (r : D.V (i,j) ⟶ D.V (j,i)),
        r ≫ D.f j i ≫ (e j).hom ≫ pullback.fst _ _ =
          D.f i j ≫ (e i).hom ≫ pullback.fst _ _ ↔ r = D.t i j) ∧
      (∀ (T : Scheme.{u}) (i j : D.J) (x : T ⟶ D.U i) (y : T ⟶ D.U j),
        x ≫ q i ≫ U.f (idx i) = y ≫ q j ≫ U.f (idx j) →
        (x ≫ (e i).hom ≫ pullback.fst _ _ = y ≫ (e j).hom ≫ pullback.fst _ _ ↔
          ∃! v : T ⟶ D.V (i,j), v ≫ D.f i j = x ∧ v ≫ D.t i j ≫ D.f j i = y)) := by
  obtain ⟨A, p, e, second, transition⟩ := scheme_cocycle_glue U D idx q overlap
  refine ⟨A, p, e, second, transition, ?_⟩
  intro T i j x y base
  let a := fun k => (e k).hom ≫ pullback.fst p (U.f (idx k))
  have compat (v : T ⟶ D.V (i,j)) :
      (v ≫ D.t i j ≫ D.f j i) ≫ a j = (v ≫ D.f i j) ≫ a i := by
    simp only [a, Category.assoc]
    rw [(transition i j (D.t i j)).mpr rfl]
  change x ≫ a i = y ≫ a j ↔ _
  constructor
  · intro h
    have hb : x ≫ (q i ≫ U.f (idx i)) = (y ≫ q j) ≫ U.f (idx j) := by
      rw [Category.assoc]
      exact base
    let v := (overlap i j).lift x (y ≫ q j) hb
    have hv : v ≫ D.f i j = x := (overlap i j).lift_fst _ _ _
    refine ⟨v, ⟨hv, ?_⟩, ?_⟩
    · apply (cancel_mono ((e j).hom ≫ pullback.fst p (U.f (idx j)))).mp
      exact (compat v).trans (by rw [hv]; exact h)
    · intro w hw
      exact (cancel_mono (D.f i j)).mp (hw.1.trans hv.symm)
  · rintro ⟨v, ⟨hx, hy⟩, _⟩
    rw [← hx, ← hy]
    exact (compat v).symm

end Q473.SchemeCocycle1240
