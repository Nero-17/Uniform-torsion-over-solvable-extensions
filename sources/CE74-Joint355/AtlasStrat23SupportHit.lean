import AtlasStrat23NamedHit
import AtlasStrat23SupportFinite

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Strat22 Atlas Atlas.Query Extend19 Payload

set_option maxHeartbeats 1800000 in
theorem wideSupportLeafHit {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (x : WidthKey I D) (n : ℕ)
    (E G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (surj : Function.Surjective (layerCoeff F cs f N n))
    (u : MvPolynomial (baseIndex x) (F n) →+*
      (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      chartIdeal (E.map (decodeEquation (layerCoeff F cs f N n)))
        (G.map (decodeEquation (layerCoeff F cs f N n))).prod))
    (hu : u = (chartBaseMap (E.map (decodeEquation (layerCoeff F cs f N n)))
      (G.map (decodeEquation (layerCoeff F cs f N n))).prod).toRingHom)
    [IsDomain (MvPolynomial (baseIndex x) (F n) ⧸ RingHom.ker u)]
    (dim : genericZero (RingHom.kerLift u)) :
    ∃ (s : MvPolynomial (baseIndex x) (F n)) (q : EquationCode (baseIndex x ⊕ pointIndex J x)),
      u s ≠ 0 ∧ decodeEquation (layerCoeff F cs f N n) q =
        MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x) s ∧
      ∃ d, wideInsideCheck J D eB eX F cs f N z P rep x (n,E,q :: G) (.leaf d) 0 = true := by
  letI : Finite (baseIndex x) := Finite.of_injective _ (eB x).injective
  letI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  exact wideNamedLeafHit J D eB eX F cs f N z P rep x n E G surj (fun s => u s ≠ 0)
    (support_chart_finite (layerCoeff F cs f N n) (eB x) (eX x) E G u hu dim)

#print axioms wideSupportLeafHit
end Q473Plus.Effect.FiniteProof.Leaf19
