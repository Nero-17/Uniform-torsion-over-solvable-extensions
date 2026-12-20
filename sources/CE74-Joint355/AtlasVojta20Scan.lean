import AtlasVojta20Table
import SearchEmbeddingScan
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags Atlas Extend19
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [NumberField K] {a : Ranked K} {n : ℕ}

def scannedSeedTable (C : SeedAtlas a n)
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) : Prop :=
  let ps := C.E.map (fun p => p.poly id)
  ∃ i j : ℕ, ∃ hi : absoluteAccept i = true, ∃ hj : absoluteAccept j = true,
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
    ∃ (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
      (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L.val) (c : Coeff)
      (f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j))
      (ts : List (EquationCode (Fin C.m))),
      (∃ p : Coeff, decodeCoeff p = absoluteRational i ∧
        ∀ [DecidableEq (AdjoinRoot (absoluteRational j))],
          embeddingScan (AdjoinRoot.root (absoluteRational j)) p (Encodable.encode c) = some c) ∧
      (∃ code : ℕ, Encodable.decode code = some (i,j,c,ts)) ∧
      f (AdjoinRoot.root (absoluteRational i)) =
        Payload.value (AdjoinRoot.root (absoluteRational j)) c ∧
      (∀ x, eL (f x) = algebraMap K L.val (eK x)) ∧
      ts.map (decodeEquation (fun n => eK (coeffAt i hi n))) = ps ∧
      ts.map (decodeEquation (fun n => eL (f (coeffAt i hi n)))) =
        ps.map (MvPolynomial.map (algebraMap K L.val))

theorem finiteSeedTable.scanned {C : SeedAtlas a n}
    {L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}}
    (h : finiteSeedTable C L) : scannedSeedTable C L := by
  obtain ⟨i,j,hi,hj,eK,eL,c,f,ts,hf,comm,base,extended⟩ := h
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  letI := absoluteNumberField j hj
  obtain ⟨p,hp⟩ := monic_complete (absoluteRational i)
    (((absoluteAccept_spec i).mp hi).1.map (algebraMap ℤ ℚ))
  refine ⟨i,j,hi,hj,eK,eL,c,f,ts,⟨monicCode p,hp,?_⟩,
    ⟨Encodable.encode (i,j,c,ts),Encodable.encodek _⟩,hf,comm,base,extended⟩
  intro dec
  rw [embeddingScan_iff _ _ i hp,Encodable.encodek]
  refine ⟨rfl,f,hf,?_⟩
  intro g hg
  exact AdjoinRoot.algHom_ext (hg.trans hf.symm)
#print axioms finiteSeedTable.scanned
end Q473Plus.Effect.FiniteProof

