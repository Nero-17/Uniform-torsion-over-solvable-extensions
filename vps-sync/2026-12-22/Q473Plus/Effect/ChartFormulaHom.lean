import Q473Plus.Effect.ChartFormula
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a p r d : ℕ}

theorem chart_recode_poly (c : R → Ω) (P : Formula R (Fin 1 × Fin r)) :
    (P.recode Formula.coeff (fun z => .var z.2)).poly c =
      MvPolynomial.rename Prod.snd (P.poly c) := by
  induction P <;> simp_all [Formula.recode, Formula.poly]

theorem chart_snd_hom (P : MvPolynomial (Fin 1 × Fin r) Ω) (hp : P.IsHomogeneous d) :
    (MvPolynomial.rename Prod.snd P).IsHomogeneous d := by
  classical
  rw [P.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro e he
  rw [monomial_eq, map_mul, rename_C]
  apply IsHomogeneous.C_mul
  rw [Finsupp.prod, map_prod]
  simp only [map_pow, rename_X]
  have deg : ∑ i ∈ e.support, e i = d := by
    have h := hp (mem_support_iff.mp he)
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using h
  rw [← deg]
  apply IsHomogeneous.prod _ _ (fun i => e i)
  intro i _
  simpa using (isHomogeneous_X Ω i.2).pow (e i)

theorem chartFormula_hom (c : R → k) (one : R) (mon : Fin a → Formula R (Fin r))
    (slot : Fin a → Fin a → Fin p) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val) :
    ∀ i, ∃ n, (((chartFormula one mon slot i).recode Formula.coeff
      (fun z => .var z.2)).poly (familyCoeff c x)).IsHomogeneous n := by
  intro i
  refine ⟨d, ?_⟩
  rw [chart_recode_poly]
  apply chart_snd_hom
  simp only [chartFormula_poly, basis]
  apply Submodule.sub_mem (homogeneousSubmodule (Fin 1 × Fin r) Ω d)
  · exact (L (Pi.single i 1)).property
  · apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (L (Pi.single j 1)).property

end Q473Plus.Effect.Atlas.Query


