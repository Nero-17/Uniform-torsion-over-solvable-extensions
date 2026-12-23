import s04_1240_1_pair_b
import s04_1240_2_hilbert_ops_torsion_points

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473.LocalLaws1240 Q473.LocalLaws1240.Torsion
open Q473Plus.Effect.Payload.HilbertGroup

namespace Q473.Descent1240

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem overlap_multiplication {S : Scheme.{0}} (U : Scheme.OpenCover.{0} S)
    (D : Scheme.GlueData.{0}) (idx : D.J ≃ U.I₀)
    (r : ∀ i, D.U i ⟶ U.X (idx i))
    (overlap : ∀ i j, IsPullback (D.f i j) (D.t i j ≫ D.f j i ≫ r j)
      (r i ≫ U.f (idx i)) (U.f (idx j)))
    (E : ∀ i, Ops (r i))
    (preserve : ∀ (i j : D.J) (X : Scheme.{0}) (b : X ⟶ U.X (idx i))
      (c : X ⟶ U.X (idx j)) (h : b ≫ U.f (idx i) = c ≫ U.f (idx j)),
      let τ := movePoint U D idx r overlap i j b c h
      (∀ x y, τ (mul (E i) x y) = mul (E j) (τ x) (τ y)) ∧
      τ (unitPt (E i) b) = unitPt (E j) c)
    (N : ℕ) (hm : ∀ i, IsFinite (m (E i) N) ∧ Flat (m (E i) N) ∧
      Surjective (m (E i) N) ∧ Etale (m (E i) N)) (i j : D.J) :
    ∃ v : D.V (i,j) ⟶ D.V (i,j),
      v ≫ D.f i j = D.f i j ≫ m (E i) N ∧
      v ≫ (D.t i j ≫ D.f j i) = (D.t i j ≫ D.f j i) ≫ m (E j) N ∧
      IsPullback (D.f i j) v (m (E i) N) (D.f i j) ∧ EffectiveEpi v := by
  let b := D.f i j ≫ r i
  let c := D.t i j ≫ D.f j i ≫ r j
  have h : b ≫ U.f (idx i) = c ≫ U.f (idx j) := by
    unfold b
    rw [Category.assoc]
    exact (overlap i j).w
  let x : Pt (r i) b := ⟨D.f i j, rfl⟩
  let τ := movePoint U D idx r overlap i j b c h
  obtain ⟨hprod, hone⟩ := preserve i j _ b c h
  have commute (n : ℕ) : τ (timesPt (E i) x n) = timesPt (E j) (τ x) n := by
    induction n with
    | zero => rw [times_zero, times_zero]; exact hone
    | succ n ih =>
      rw [times_succ, times_succ]
      exact (hprod _ _).trans (congrArg (fun y => mul (E j) y (τ x)) ih)
  have hb (y : Pt (r i) b) : y.val ≫ r i ≫ U.f (idx i) = c ≫ U.f (idx j) := by
    rw [← Category.assoc, y.property, h]
  let L := fun y : Pt (r i) b => (overlap i j).lift y.val c (hb y)
  have fst (y : Pt (r i) b) : L y ≫ D.f i j = y.val :=
    (overlap i j).lift_fst _ _ _
  have snd (y : Pt (r i) b) : L y ≫ c = c :=
    (overlap i j).lift_snd _ _ _
  have hx : L x = 𝟙 _ := (overlap i j).hom_ext
    ((fst x).trans (Category.id_comp (D.f i j)).symm)
    ((snd x).trans (Category.id_comp c).symm)
  have tx : (τ x).val = D.t i j ≫ D.f j i := by
    change L x ≫ D.t i j ≫ D.f j i = _
    rw [hx, Category.id_comp]
  let v := L (timesPt (E i) x (2*N))
  have hv : v ≫ D.f i j = D.f i j ≫ m (E i) N :=
    (fst (timesPt (E i) x (2*N))).trans (Torsion.eval (E i) N x).symm
  have hv' : v ≫ (D.t i j ≫ D.f j i) = (D.t i j ≫ D.f j i) ≫ m (E j) N := by
    change (τ (timesPt (E i) x (2*N))).val = _
    rw [commute, ← Torsion.eval (E j) N (τ x), tx]
  have hp : IsPullback (D.f i j) v (m (E i) N) (D.f i j) := by
    refine IsPullback.of_bot ?_ hv.symm (overlap i j)
    have he : m (E i) N ≫ r i = r i :=
      (multiplication (E i).M (E i).hM (E i).e (E i).he (2*N)).property
    have hc : v ≫ c = c := snd (timesPt (E i) x (2*N))
    change IsPullback (D.f i j) (v ≫ c) (m (E i) N ≫ r i ≫ U.f (idx i)) (U.f (idx j))
    rw [hc, ← Category.assoc, he]
    exact overlap i j
  refine ⟨v, hv, hv', hp, ?_⟩
  obtain ⟨hf, hfl, hs, het⟩ := hm i
  haveI : IsFinite v := MorphismProperty.of_isPullback (P := @IsFinite) hp hf
  haveI : Flat v := MorphismProperty.of_isPullback (P := @Flat) hp hfl
  haveI : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) hp hs
  haveI : Etale v := MorphismProperty.of_isPullback (P := @Etale) hp het
  infer_instance

end Q473.Descent1240
