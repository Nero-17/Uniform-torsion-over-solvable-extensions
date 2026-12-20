import SearchPowerCut
namespace Q473Plus.Effect.FiniteProof
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000

theorem acceptedRoot_cut (i : ℕ) (hi : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    letI := absoluteNumberField i hi
    ∀ [DecidableEq (AdjoinRoot (absoluteRational i))],
      let w := fun k : Fin (absolutePolynomial i).natDegree =>
        AdjoinRoot.root (absoluteRational i) ^ k.val
      ∃ hit : ∀ a b, ∃ n, traceColumnTest w a b n = true,
        let D := discCodeBound (basisMatrixCode w hit)
        let r := (absolutePolynomial i).natDegree
        let d := (NumberField.discr (AdjoinRoot (absoluteRational i))).natAbs
        r = Module.finrank ℚ (AdjoinRoot (absoluteRational i)) ∧ d ≤ D ∧
        ∀ (N : ℤ) (h : ℝ), h / r ≤ (h / r)/2 + Real.log d / r + absoluteCut N D →
          h ≤ h/2 + Real.log d / r + N := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  letI := absoluteNumberField i hi
  intro _
  rw [← absolutePower_dim i hi]
  let p := absolutePower i hi
  have ha : IsIntegral ℤ p.gen := (absolutePower_integral i hi).1
  have hw : (fun k : Fin p.dim => AdjoinRoot.root (absoluteRational i) ^ k.val) = (fun k => p.basis k) :=
    funext fun k => (p.basis_eq_pow k).symm
  rw [hw]
  let hit := discColumns p ha
  have disc := (absolutePower_discBound i hi hit).2
  refine ⟨hit, p.finrank.symm, disc, ?_⟩
  intro N h
  exact normalize_cut_bound_actual _ _ _ p.finrank.symm disc N

#print axioms acceptedRoot_cut
end Q473Plus.Effect.FiniteProof
