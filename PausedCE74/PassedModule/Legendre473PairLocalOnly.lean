import Legendre473PairOpenLift
import Legendre473AddSeparatedGlue

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem pair_local_only {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
      a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧ ActualPairAddition plus := by
  let cover := pairOpenSource.left.openCoverOfIsOpenCover U hU
  have agree (i j : ι) (L : Type) [Field L]
      (a : Spec (.of L) ⟶ (U i).toScheme) (b : Spec (.of L) ⟶ (U j).toScheme)
      (hab : a ≫ (U i).ι = b ≫ (U j).ι) :
      a ≫ (f i).left = b ≫ (f j).left := by
    obtain ⟨r, hr⟩ := Spec.map_surjective ((a ≫ (U i).ι) ≫ pairOpenSource.hom)
    letI : Algebra ℚ L := r.hom.toAlgebra
    letI : CharZero L := ⟨by
      intro m n h
      apply Nat.cast_injective (R := ℚ)
      apply (algebraMap ℚ L).injective
      simpa only [map_natCast] using h⟩
    let x : fieldSource L ⟶ pairOpenSource := Over.homMk (a ≫ (U i).ι) hr.symm
    obtain ⟨p, hp⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.fst)
    obtain ⟨q, hq⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.snd)
    have hx : x = prod.lift (fieldPoint p) (fieldPoint q) := by
      apply prod.hom_ext
      · rw [prod.lift_fst, hp]
      · rw [prod.lift_snd, hq]
    have ha : a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left :=
      congrArg (fun t : fieldSource L ⟶ pairOpenSource => t.left) hx
    exact (eval i L p q a ha).trans (eval j L p q b (hab.symm.trans ha)).symm
  obtain ⟨m, hm⟩ := legendre_add_glue_on_fields cover (fun i => (f i).left)
    (fun i => Over.w (f i)) (by
      intro i j L inst u
      rw [← Category.assoc, ← Category.assoc]
      apply agree i j L
      rw [Category.assoc, Category.assoc]
      change u ≫ pullback.fst (cover.f i) (cover.f j) ≫ cover.f i =
        u ≫ pullback.snd (cover.f i) (cover.f j) ≫ cover.f j
      rw [pullback.condition])
  have hm' (i : ι) : (U i).ι ≫ m.left = (f i).left := hm i
  apply pair_open_glue_local U hU f _ eval
  intro i j
  rw [← hm' i, ← hm' j, ← Category.assoc, ← Category.assoc, pullback.condition]

end Q473.Legendre473
