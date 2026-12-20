import SearchEmbeddingScan
import SearchExtend19Absolute

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload
set_option synthInstance.maxSize 4500

theorem scannedTables {ι L : Type} [Field L] [DecidableEq L] [NumberField L]
    (a : L) (p : Coeff) (i : ℕ) (hi : absoluteAccept i = true)
    (hp : decodeCoeff p = absoluteRational i) (n : ℕ) (c : Coeff)
    (ok : embeddingScan a p n = some c) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    ∃ f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] L,
      f (AdjoinRoot.root (absoluteRational i)) = Payload.value a c ∧
      ∀ ts : List (EquationCode ι),
        ts.map (decodeEquation (fun k => f (coeffAt i hi k))) =
          (ts.map (decodeEquation (coeffAt i hi))).map (MvPolynomial.map f.toRingHom) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  obtain ⟨_,f,hf,_⟩ := (embeddingScan_iff a p i hp n c).mp ok
  exact ⟨f,hf,fun ts => decodedTable (coeffAt i hi) f.toRingHom ts⟩

#print axioms scannedTables
end Q473Plus.Effect.FiniteProof.Extend19
