import Q473HilbertChartSample
import Q473HilbertListFirst

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof
open Q473Plus.Effect.FiniteProof.Extend19 Q473Plus.Effect.Degree

theorem chartOrbitOrdered473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Algebra K ℂ] [Encodable K] {d n : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K) (hx : x ∈ xs)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ U, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
      (Empty.elim : Empty → ℂ)) :
    ∀ left right : List (J × Fin d → K),
      let ordered := (left ++ xs) ++ (x :: right)
      let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
        (fieldDecision decideAtlas α field rep)
      (Encodable.decode (Encodable.encode ordered) : Option (List (J × Fin d → K))) = some ordered ∧
      hilbertListTest473 test (Encodable.encode ordered) = true ∧
      ∃ i ≤ Encodable.encode ordered, (∃ ys : List (J × Fin d → K),
        (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧ test ys = true) ∧
        ∀ j < i, hilbertListTest473 test j = false := by
  intro left right
  let ordered := (left ++ xs) ++ (x :: right)
  have mem : x ∈ ordered := List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have h := chartOrbitSample473 α field rep table a E U ordered valid orbit code
    x mem closed opened classifies ordered (Or.inr rfl)
  exact ⟨Encodable.encodek ordered, hilbertListFirst473
    (fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)) ordered h⟩

end Q473Plus.Effect.Payload

