import Q473Plus.Effect.TransitionRatioCode
import Q473Plus.Effect.TableScalars
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {K I J : Type} [Field K] {n : ℕ}

def tableUnitCode (test : Formula K (Fin n) → Bool) (j : J → Fin n)
    (p : J → J → FractionPair K n) (j₀ i : J) : FractionPair K n :=
  transitionRatioCode test j p i j₀

theorem tableUnitCode_correct {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ projective I)
    [Algebra K X.functionField] (e : Fin n ≃ I) (idx : J → live g) (base : live g)
    (test : Formula K (Fin n) → Bool)
    (hz : ∀ u, test u = true ↔ chartExpression (fun k => genericRatios g base (e k)) u = 0)
    (p : J → J → FractionPair K n) (c : J → J → X.functionField)
    (hp : ∀ i q, representsFraction (fun k => genericRatios g (idx i) (e k)) (p i q) (c q i))
    (j₀ : J) (nz : ∀ i, c j₀ i ≠ 0) (i : J) :
    representsFraction (fun k => genericRatios g base (e k))
      (tableUnitCode test (fun j => e.symm (idx j).val) p j₀ i)
      (tableScalars c j₀ nz i : X.functionField) :=
  transitionRatioCode_rep g e idx base test hz p i j₀ (hp i j₀)
end Q473Plus.Effect.Payload

