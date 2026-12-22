import Q473Plus.Effect.DivisorEquations
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r n p : ℕ}
theorem divisor_piece (c : ℕ → k) (hc : c 0 = 1)
    (D : Submodule Ω (MvPolynomial (Fin r) Ω))
    (hd : D ≤ homogeneousSubmodule (Fin r) Ω n)
    (size : finrank Ω D ≤ chartCount r n) [FiniteDimensional Ω D] :
    ∃ u : Fin (chartCount r n * r^n) → Ω, ∀ x : Fin p → Ω,
      equations (familyCoeff c (Sum.elim u x))
        (wordDivisor 0 (fun _ : Fin (chartCount r n) => n)
          (divisorSlots r (chartCount r n) n)) =
        Ideal.span (D : Set (MvPolynomial (Fin r) Ω)) := by
  classical
  let B := Module.finBasis Ω D
  let F := fun i : Fin (chartCount r n) =>
    if hi : i.val < finrank Ω D then (B ⟨i.val,hi⟩).val else 0
  have incl (i) : F i ∈ D := by
    unfold F
    split
    · exact Subtype.property _
    · exact D.zero_mem
  obtain ⟨u,hu⟩ := divisor_equations (p := p) c hc F (fun i => hd (incl i))
  refine ⟨u,fun x => (hu x).trans ?_⟩
  apply le_antisymm
  · exact Ideal.span_mono (Set.range_subset_iff.mpr incl)
  · apply Ideal.span_le.mpr
    intro z hz
    change z ∈ D at hz
    let J := Ideal.span (Set.range F)
    have sub : ⊤ ≤ (J.restrictScalars Ω).comap D.subtype := by
      rw [← B.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (B i).val ∈ J
      apply Ideal.subset_span
      exact ⟨Fin.castLE size i, by simp [F,i.isLt]⟩
    exact sub (show (⟨z,hz⟩ : D) ∈ ⊤ from trivial)
end Q473Plus.Effect.RankTables.StandardChart
