import Q473Plus.Effect.HomogeneousWords
import Q473Plus.Effect.EquationChart
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r n s p : ℕ}
theorem divisor_equations (c : ℕ → k) (hc : c 0 = 1)
    (P : Fin s → MvPolynomial (Fin r) Ω) (h : ∀ i, (P i).IsHomogeneous n) :
    ∃ u : Fin (s * r^n) → Ω, ∀ x : Fin p → Ω,
      equations (familyCoeff c (Sum.elim u x))
        (wordDivisor 0 (fun _ : Fin s => n) (divisorSlots r s n)) =
        Ideal.span (Set.range P) := by
  choose v hv using fun i => homogeneous_words (P i) (h i)
  let u := fun j => v ((divisorSlots r s n).symm j).1 ((divisorSlots r s n).symm j).2
  refine ⟨u,fun x => ?_⟩
  unfold equations
  congr 2
  funext i
  simp only [wordDivisor,wordFormula_poly c 0 hc,u,Equiv.symm_apply_apply]
  exact (hv i).symm
end Q473Plus.Effect.RankTables.StandardChart
