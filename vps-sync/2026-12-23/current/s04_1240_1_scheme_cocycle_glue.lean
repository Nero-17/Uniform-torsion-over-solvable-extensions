import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Q473.SchemeCocycle1240

private theorem range_of_cartesian {V X Y S : Scheme.{u}}
    {a : V ⟶ X} {b : V ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback a b f g) :
    Set.range a = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst]
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨h.isoPullback.hom v, by
      rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨h.isoPullback.inv v, by
      rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- D consists only of charts, overlaps, and the double and triple transition
maps with the cocycle identities. The cartesian condition expresses that
the overlap on chart i is its restriction to the base open j. The second
leg is read via the given transition, so this also specifies its base map. -/
theorem scheme_cocycle_glue {S : Scheme.{u}} (U : Scheme.OpenCover.{u} S)
    (D : Scheme.GlueData.{u}) (idx : D.J ≃ U.I₀)
    (q : ∀ i, D.U i ⟶ U.X (idx i))
    (overlap : ∀ i j, IsPullback (D.f i j) (D.t i j ≫ D.f j i ≫ q j)
      (q i ≫ U.f (idx i)) (U.f (idx j))) :
    ∃ (A : Scheme.{u}) (p : A ⟶ S)
      (e : ∀ i, D.U i ≅ pullback p (U.f (idx i))),
      (∀ i, (e i).hom ≫ pullback.snd _ _ = q i) ∧
      (∀ i j (r : D.V (i,j) ⟶ D.V (j,i)),
        r ≫ D.f j i ≫ (e j).hom ≫ pullback.fst _ _ =
          D.f i j ≫ (e i).hom ≫ pullback.fst _ _ ↔ r = D.t i j) := by
  let a := fun i => q i ≫ U.f (idx i)
  have compat (i j : D.J) : D.f i j ≫ a i = (D.t i j ≫ D.f j i) ≫ a j := by
    simpa only [a, Category.assoc] using (overlap i j).w
  obtain ⟨p, hp⟩ : ∃ p : D.glued ⟶ S, ∀ i, D.ι i ≫ p = a i := by
    let p : D.glued ⟶ S := Multicoequalizer.desc D.toGlueData.diagram S a
      (by rintro ⟨i,j⟩; exact compat i j)
    exact ⟨p, fun i => Multicoequalizer.π_desc D.toGlueData.diagram S a
      (by rintro ⟨k,l⟩; exact compat k l) i⟩
  have ranges (i : D.J) :
      Set.range (D.ι i) = Set.range (pullback.fst p (U.f (idx i))) := by
    rw [Scheme.Pullback.range_fst]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨q i y, ?_⟩
      change (a i) y = (D.ι i ≫ p) y
      rw [hp]
    · intro hx
      obtain ⟨j, y, rfl⟩ := D.ι_jointly_surjective x
      change p (D.ι j y) ∈ Set.range (U.f (idx i)) at hx
      rw [← Scheme.Hom.comp_apply, hp] at hx
      have hy : y ∈ Set.range (D.f j i) := by
        rw [range_of_cartesian (overlap j i)]
        exact hx
      obtain ⟨v, rfl⟩ := hy
      refine ⟨(D.t j i ≫ D.f i j) v, ?_⟩
      change ((D.t j i ≫ D.f i j) ≫ D.ι i) v = (D.f j i ≫ D.ι j) v
      rw [Category.assoc, D.glue_condition]
  let e := fun i => IsOpenImmersion.isoOfRangeEq (D.ι i)
    (pullback.fst p (U.f (idx i))) (ranges i)
  have first (i : D.J) : (e i).hom ≫ pullback.fst _ _ = D.ι i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨D.glued, p, e, ?_, ?_⟩
  · intro i
    rw [← cancel_mono (U.f (idx i)), Category.assoc, ← pullback.condition,
      ← Category.assoc, first]
    exact hp i
  · intro i j r
    rw [first, first, ← D.glue_condition i j]
    exact ⟨fun h => (cancel_mono (D.f j i ≫ D.ι j)).mp h,
      fun h => by rw [h]⟩

end Q473.SchemeCocycle1240
