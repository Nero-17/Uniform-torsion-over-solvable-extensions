import SearchAbsoluteCoeff
import SearchEmbeddingHit

namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload
set_option synthInstance.maxSize 4500

theorem absoluteCandidate_iff (i j : ℕ) (hj : absoluteAccept j = true) (c : Coeff) :
    letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
    aeval (Payload.value (AdjoinRoot.root (absoluteRational j)) c) (absoluteRational i) = 0 ↔
      ∃! f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
        f (AdjoinRoot.root (absoluteRational i)) =
          Payload.value (AdjoinRoot.root (absoluteRational j)) c :=
  absoluteEmbedding_iff i _

theorem absoluteCandidate_value (j : ℕ) (hj : absoluteAccept j = true)
    (y : AdjoinRoot (absoluteRational j)) :
    letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
    ∃ c : Coeff, Payload.value (AdjoinRoot.root (absoluteRational j)) c = y := by
  classical
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  letI := absoluteNumberField j hj
  let c := Payload.encode (AdjoinRoot.root (absoluteRational j)) (absoluteRootCoeff j hj).property.2 y
  exact ⟨c.val,c.property⟩

theorem absoluteCandidate_hit (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] (σ : K →ₐ[ℚ] L) :
    ∃ i j : ℕ, absoluteAccept i = true ∧ ∃ hj : absoluteAccept j = true,
      letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
      ∃ (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
        (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L) (c : Coeff),
        aeval (Payload.value (AdjoinRoot.root (absoluteRational j)) c) (absoluteRational i) = 0 ∧
        ∀ f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
          f (AdjoinRoot.root (absoluteRational i)) =
            Payload.value (AdjoinRoot.root (absoluteRational j)) c →
          ∀ x, eL (f x) = σ (eK x) := by
  obtain ⟨i,j,hi,hj,eK,eL,y,hy,_,comm⟩ := absoluteEmbedding_hit K L σ
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  obtain ⟨c,hc⟩ := absoluteCandidate_value j hj y
  refine ⟨i,j,hi,hj,eK,eL,c,?_⟩
  rw [hc]
  exact ⟨hy,comm⟩

#print axioms absoluteCandidate_iff
#print axioms absoluteCandidate_value
#print axioms absoluteCandidate_hit
end Q473Plus.Effect.FiniteProof
