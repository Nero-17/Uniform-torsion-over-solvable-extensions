import Legendre473OverChartEvaluation

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev decodedPair := fieldTarget ⨯ fieldTarget

def decodedValue473 {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (x : fieldSource L ⟶ fieldTarget) :=
  pointEquiv L ((fieldPointEquiv L).symm x)

theorem decoded_pair_global {ι : Type} (U : ι → decodedPair.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ decodedPair.hom) ⟶ fieldTarget)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (a : fieldSource L ⟶ Over.mk ((U i).ι ≫ decodedPair.hom))
      (x : fieldSource L ⟶ decodedPair), a.left ≫ (U i).ι = x.left →
      decodedValue473 (a ≫ f i) =
        decodedValue473 (x ≫ prod.fst) + decodedValue473 (x ≫ prod.snd)) :
    ∃ plus : decodedPair ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L] (x : fieldSource L ⟶ decodedPair),
        decodedValue473 (x ≫ plus) =
          decodedValue473 (x ≫ prod.fst) + decodedValue473 (x ≫ prod.snd) := by
  have h := chart_pair_over_evaluation U hU f (by
    intro i L inst alg char p q a ha
    have e := eval i L a (prod.lift (fieldPoint p) (fieldPoint q)) ha
    rw [prod.lift_fst, prod.lift_snd] at e
    apply (fieldPointEquiv L).symm.injective
    apply (pointEquiv L).injective
    unfold decodedValue473 at e
    change _ = pointEquiv L ((fieldPointEquiv L).symm
      (fieldPointEquiv L ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact e.trans (congrArg₂ (· + ·)
      (congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply p))
      (congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply q))))
  obtain ⟨plus, hf, hp⟩ := h
  refine ⟨plus, hf, ?_⟩
  intro L inst alg char x
  obtain ⟨p, h₁⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.fst)
  obtain ⟨q, h₂⟩ := (fieldPoint_bijective (K := L)).surjective (x ≫ prod.snd)
  have hx : x = prod.lift (fieldPoint p) (fieldPoint q) := by
    apply prod.hom_ext
    · rw [prod.lift_fst, h₁]
    · rw [prod.lift_snd, h₂]
  rw [hx, hp L p q, prod.lift_fst, prod.lift_snd]
  have decode (r : Option (FinitePoint L)) :
      decodedValue473 (fieldPoint r) = pointEquiv L r :=
    congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply r)
  rw [decode, decode, decode, Equiv.apply_symm_apply]

end Q473.Legendre473
