import Q473Plus.Effect.DivisorPiece
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r n p : ℕ}
theorem divisor_table (c : ℕ → k) (hc : c 0 = 1)
    (D : Submodule Ω (MvPolynomial (Fin r) Ω))
    (hd : D ≤ homogeneousSubmodule (Fin r) Ω n) :
    ∃ u : Fin (chartCount r n * r^n) → Ω, ∀ x : Fin p → Ω,
      equations (familyCoeff c (Sum.elim u x))
        (wordDivisor 0 (fun _ : Fin (chartCount r n) => n)
          (divisorSlots r (chartCount r n) n)) =
        Ideal.span (D : Set (MvPolynomial (Fin r) Ω)) := by
  let j := fun i : Fin r => ((0 : Fin 1),i)
  let L := ((MvPolynomial.rename j : MvPolynomial (Fin r) Ω →ₐ[Ω] _).toLinearMap.comp
    D.subtype).codRestrict (homogeneousSubmodule (Fin 1 × Fin r) Ω n)
      (fun v => IsHomogeneous.rename_isHomogeneous (f := j) (hd v.property))
  have inj : Function.Injective L := by
    intro x y e
    apply Subtype.ext
    apply MvPolynomial.rename_injective j (fun _ _ h => congrArg Prod.snd h)
    exact congrArg Subtype.val e
  obtain ⟨e,_⟩ := chart_standard_basis (Ω := Ω) c 0 hc r n
  let F := e.symm.toLinearMap.comp L
  have hi : Function.Injective F := e.symm.injective.comp inj
  let _ : FiniteDimensional Ω D := FiniteDimensional.of_injective F hi
  apply divisor_piece c hc D hd
  simpa using LinearMap.finrank_le_finrank_of_injective hi
end Q473Plus.Effect.RankTables.StandardChart
