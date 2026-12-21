import Q473HilbertChartFirst
import Q473HilbertChartOrbitData

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

noncomputable def finiteCoefficients473 (I K : Type) [Fintype I] [Zero K] [Encodable K] :
    Encodable (I → K) :=
  Encodable.ofLeftInverse
    (fun f : I → K => List.ofFn (fun i => f ((Fintype.equivFin I).symm i)))
    (fun xs : List K => fun i : I => (xs[(Fintype.equivFin I i).val]?).getD 0)
    (by
      intro f
      funext i
      have h := (Fintype.equivFin I i).isLt
      simp [List.getElem?_eq_getElem, h])

theorem chartOrbitHit_finite_first473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Fintype J] [DecidableEq J]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E U xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true)
    {X Y : Scheme.{0}} (cover : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (f : ∀ i, cover.X i ⟶ Y) :
    letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
            (Empty.elim : Empty → ℂ) ∧
          (HilbertChartInterpretation cover p q f (id : K → K) valid orbit (code x) ℂ →
            Nonempty (HilbertOrbitData cover p q f ℂ)) := by
  letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
  exact chartOrbitHit_first473 α field rep table a E U xs valid orbit code hit cover p q f

end Q473Plus.Effect.Payload

