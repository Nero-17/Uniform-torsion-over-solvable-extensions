import SearchAbsoluteCandidates
import SearchExtend19Surj

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload
set_option synthInstance.maxSize 4500

noncomputable def coeffAt (i : ℕ) (hi : absoluteAccept i = true) (n : ℕ) :
    AdjoinRoot (absoluteRational i) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  exact Payload.value (AdjoinRoot.root (absoluteRational i))
    ((Encodable.decode (α := Coeff) n).getD (absoluteRootCoeff i hi).val)

theorem coeffAt_surj (i : ℕ) (hi : absoluteAccept i = true) :
    Function.Surjective (coeffAt i hi) := by
  intro y
  obtain ⟨c,hc⟩ := absoluteCandidate_value i hi y
  refine ⟨Encodable.encode c,?_⟩
  unfold coeffAt
  rw [Encodable.encodek]
  exact hc

theorem absoluteTables {ι : Type} (i : ℕ) (hi : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    ∀ ps : List (MvPolynomial ι (AdjoinRoot (absoluteRational i))),
    ∃ ts : List (EquationCode ι), ts.map (decodeEquation (coeffAt i hi)) = ps := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  intro ps
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨t,ht⟩ := encodeEquation _ (coeffAt_surj i hi) p
    obtain ⟨ts,hs⟩ := ih
    exact ⟨t :: ts,by rw [List.map_cons,ht,hs]⟩

#print axioms absoluteTables
end Q473Plus.Effect.FiniteProof.Extend19
