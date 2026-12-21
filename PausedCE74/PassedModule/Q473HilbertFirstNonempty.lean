import Q473HilbertFiniteFirst

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

theorem chartOrbitHit_first_nonempty473 {K J : Type} [Field K] [NumberField K]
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
        ys ≠ [] ∧ test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
            (Empty.elim : Empty → ℂ) := by
  letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
  obtain ⟨i, bound, first, ys, dec, ok, x, hx, chart, orbitOk, _⟩ :=
    chartOrbitHit_finite_first473 α field rep table a E U xs valid orbit code hit cover p q f
  refine ⟨i, bound, first, ys, dec, ?_, ok, x, hx, chart, orbitOk⟩
  intro h
  rw [h] at hx
  exact List.not_mem_nil hx

end Q473Plus.Effect.Payload

