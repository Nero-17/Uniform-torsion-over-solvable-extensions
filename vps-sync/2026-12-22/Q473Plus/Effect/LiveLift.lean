import Q473Plus.Effect.AtlasRatio
import Q473Plus.Effect.SheafValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K I S : Type} [Field K] [Field S] [Algebra K S] {n l m : ℕ}
  {X : Scheme.{0}} [IsIntegral X] {g : X ⟶ projective I}
  (e : Fin n ≃ I) (d : Fin l ≃ live g) (C : (Fin m → Fin l) → K)

def liftWords (u : Fin m → Fin n) : K :=
  ∑ w, if (fun a => e.symm (d (w a)).val) = u then C w else 0

theorem liftWords_eval (v : I → S) :
    ∑ u, liftWords e d C u • ∏ a, v (e (u a)) =
    ∑ w, C w • ∏ a, v (d (w a)).val := by
  simp only [liftWords, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem liftWords_point (y : Spec (CommRingCat.of K) ⟶ X)
    (i : live g) (h : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i)
    (z : ∑ w, C w * ∏ a, scalarValue y (projectiveRatio g (d (w a)) i) h = 0) :
    ∑ u, liftWords e d C u * ∏ a, chartScalar y h (allRatio g (e (u a)) i) = 0 := by
  exact (liftWords_eval e d C (fun j => chartScalar y h (allRatio g j i))).trans z

noncomputable def genericRatios (g : X ⟶ projective I) (i : live g) (j : I) : X.functionField :=
  X.presheaf.germ _ (genericPoint X) (live_point g i) (allRatio g j i)

theorem liftWords_generic [Algebra K X.functionField] (i : live g) :
    (∑ u, liftWords e d C u • ∏ a, genericRatios g i (e (u a))) =
      (∑ w, C w • ∏ a, (pivots g (d (w a)) : X.functionField)⁻¹) *
        (pivots g i : X.functionField) ^ m := by
  rw [liftWords_eval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  change C w • (∏ a, ratioGeneric g (d (w a)) i) = _
  simp only [projective_ratios,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Algebra.smul_def]
  ac_rfl
end Q473Plus.Effect.Payload
