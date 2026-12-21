import Q473HilbertChartOrbitHit

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof
open Q473Plus.Effect.FiniteProof.Extend19 Q473Plus.Effect.Degree

theorem chartOrbitSample473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Algebra K ℂ] [Encodable K] {d n : ℕ}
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
    ∀ ys : List (J × Fin d → K), (ys = [x] ∨ ys = xs) →
      chartOrbitHit α table a E U ys valid orbit code
        (fieldDecision decideAtlas α field rep) = true := by
  intro ys h
  apply (chartOrbitHit_iff α field rep table a E U ys valid orbit code).2
  refine ⟨x, ?_, ⟨closed, ?_⟩, classifies⟩
  · rcases h with rfl | rfl
    · exact List.mem_singleton.mpr rfl
    · exact hx
  · intro s hs vanish
    obtain ⟨i, hi⟩ := opened s hs
    exact hi (vanish i)

end Q473Plus.Effect.Payload
