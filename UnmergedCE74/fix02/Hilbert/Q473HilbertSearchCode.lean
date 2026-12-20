import Q473Hilbert1113
import HilbertSmoothClassified

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] {n : ℕ} [Encodable (PresentationCode K n)]

def decodeAtlas1113 (fallback : PresentationCode K n) (i : ℕ) : PresentationCode K n :=
  (Encodable.decode (α := PresentationCode K n) i).getD fallback

theorem searchCode1113 (fallback : PresentationCode K n)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ)) :
    ∃ k i, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) k = Option.some i ∧
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback i) = true ∧
      ∀ j < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback j) ≠ true := by
  refine scanOrbit1113_hit (fieldDecision decideAtlas α field rep) 1 valid orbit
    (decodeAtlas1113 fallback) ?_ D ?_
  · intro C
    exact ⟨Encodable.encode C, by simp [decodeAtlas1113]⟩
  · exact (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr semantic
end Q473Plus.Effect.Payload



