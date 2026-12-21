import Legendre473PairOpenGlue

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem pair_open_lift {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤) {L : Type} [Field L]
    (x : Spec (.of L) ⟶ pairOpenSource.left) :
    ∃ i : ι, ∃ a : Spec (.of L) ⟶ (U i).toScheme, a ≫ (U i).ι = x := by
  let cover := pairOpenSource.left.openCoverOfIsOpenCover U hU
  obtain ⟨i, y, hy⟩ := cover.exists_eq (x (default : PrimeSpectrum L))
  have hr : Set.range x ⊆ Set.range (U i).ι := by
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum L at p
    rw [Subsingleton.elim p (default : PrimeSpectrum L)]
    exact ⟨y, by first | exact hy | exact hy.symm⟩
  exact ⟨i, IsOpenImmersion.lift (U i).ι x hr,
    IsOpenImmersion.lift_fac (U i).ι x hr⟩

theorem pair_open_glue_local {ι : Type} (U : ι → pairOpenSource.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (hf : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ (f i).left =
      pullback.snd (U i).ι (U j).ι ≫ (f j).left)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
      a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧ ActualPairAddition plus := by
  apply pair_open_glue U hU f hf
  intro L inst alg char p q
  obtain ⟨i, a, ha⟩ := pair_open_lift U hU (L := L)
    (prod.lift (fieldPoint p) (fieldPoint q)).left
  let r := (pointEquiv L).symm (pointEquiv L p + pointEquiv L q)
  refine ⟨i, a, fieldPoint r, ha, eval i L p q a ha, ?_⟩
  exact (congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply r)).trans
    ((pointEquiv L).apply_symm_apply _)

end Q473.Legendre473
