import SearchExtend19Absolute

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1200000

theorem hitTables {ι K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] (σ : K →ₐ[ℚ] L)
    (ps : List (MvPolynomial ι K)) :
    ∃ i j : ℕ, ∃ hi : absoluteAccept i = true, ∃ hj : absoluteAccept j = true,
      letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
      letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
      ∃ (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
        (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L) (c : Coeff)
        (f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j))
        (ts : List (EquationCode ι)),
        f (AdjoinRoot.root (absoluteRational i)) =
          Payload.value (AdjoinRoot.root (absoluteRational j)) c ∧
        (∀ x, eL (f x) = σ (eK x)) ∧
        ts.map (decodeEquation (fun n => eK (coeffAt i hi n))) = ps ∧
        ts.map (decodeEquation (fun n => eL (f (coeffAt i hi n)))) =
          ps.map (MvPolynomial.map σ.toRingHom) := by
  obtain ⟨i,j,hi,hj,eK,eL,c,hc,comm⟩ := absoluteCandidate_hit K L σ
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  obtain ⟨f,hf,_⟩ := (absoluteCandidate_iff i j hj c).mp hc
  have hsurj : Function.Surjective (fun n => eK (coeffAt i hi n)) :=
    eK.surjective.comp (coeffAt_surj i hi)
  have cover : ∃ ts : List (EquationCode ι),
      ts.map (decodeEquation (fun n => eK (coeffAt i hi n))) = ps := by
    induction ps with
    | nil => exact ⟨[],rfl⟩
    | cons p ps ih =>
      obtain ⟨t,ht⟩ := encodeEquation _ hsurj p
      obtain ⟨ts,hs⟩ := ih
      exact ⟨t :: ts,by rw [List.map_cons,ht,hs]⟩
  obtain ⟨ts,ht⟩ := cover
  refine ⟨i,j,hi,hj,eK,eL,c,f,ts,hf,comm f hf,ht,?_⟩
  have he : (fun n => eL (f (coeffAt i hi n))) =
      (fun n => σ.toRingHom (eK (coeffAt i hi n))) :=
    funext (fun n => comm f hf (coeffAt i hi n))
  exact (congrArg (fun d : ℕ → L => ts.map (decodeEquation d)) he).trans
    ((decodedTable (fun n => eK (coeffAt i hi n)) σ.toRingHom ts).trans
      (congrArg (List.map (MvPolynomial.map σ.toRingHom)) ht))

#print axioms hitTables
end Q473Plus.Effect.FiniteProof.Extend19
