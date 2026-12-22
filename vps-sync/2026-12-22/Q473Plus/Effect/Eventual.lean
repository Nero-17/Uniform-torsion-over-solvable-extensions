import Q473Plus.Effect.ChartRadical
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}
set_option maxHeartbeats 1200000 in
theorem chart_eventual_truncation (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d := by
  let good (D : ℕ) (p : MvPolynomial (Fin 1 × Fin r) Ω) : Prop :=
    p ∈ P ∧ ∀ d ≥ D, ∀ n ≥ d, homogeneousComponent n p ∈ degreeSpan P d
  have mul (D : ℕ) (a p : MvPolynomial (Fin 1 × Fin r) Ω) (hp : good D p) :
      good D (a * p) := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      refine ⟨P.mul_mem_left _ hp.1, fun d hd n hn => ?_⟩
      rw [homogeneousComponent_C_mul]
      exact Ideal.mul_mem_left _ _ (hp.2 d hd n hn)
    | add a b ha hb =>
      rw [add_mul]
      refine ⟨P.add_mem ha.1 hb.1, fun d hd n hn => ?_⟩
      rw [map_add]
      exact Ideal.add_mem _ (ha.2 d hd n hn) (hb.2 d hd n hn)
    | mul_X a j ha =>
      rw [mul_comm a, mul_assoc]
      have hm := P.mul_mem_left (X j) ha.1
      refine ⟨hm, fun d hd n hn => ?_⟩
      by_cases h : n = d
      · subst n
        apply Ideal.subset_span
        exact ⟨homogeneousComponent_mem_of_mem hom hm d, homogeneousComponent_mem d _⟩
      rw [← sum_homogeneousComponent (a*p), Finset.mul_sum, map_sum]
      apply Ideal.sum_mem
      intro i _
      rw [homogeneousComponent_of_mem ((isHomogeneous_X Ω j).mul (homogeneousComponent_mem i (a*p)))]
      split
      · exact Ideal.mul_mem_left _ _ (ha.2 d hd i (by omega))
      · exact Ideal.zero_mem _
  let chain : ℕ →o Ideal (MvPolynomial (Fin 1 × Fin r) Ω) :=
    { toFun := fun D =>
        { carrier := {p | good D p}
          zero_mem' := ⟨P.zero_mem, fun d _ n _ => by rw [map_zero]; exact Ideal.zero_mem _⟩
          add_mem' := fun {a b} ha hb => by
            change good D a at ha
            change good D b at hb
            refine ⟨P.add_mem ha.1 hb.1, fun d hd n hn => ?_⟩
            rw [map_add]
            exact Ideal.add_mem _ (ha.2 d hd n hn) (hb.2 d hd n hn)
          smul_mem' := fun a p hp => mul D a p hp }
      monotone' := by
        intro i j hij p hp
        change good i p at hp
        exact ⟨hp.1, fun d hd => hp.2 d (hij.trans hd)⟩ }
  obtain ⟨D, hD⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨D, fun d hd n hn p hp h => ?_⟩
  have hgood : p ∈ chain D := by
    rw [hD (D + p.totalDegree + 1) (by omega)]
    refine ⟨hp, fun e he t ht => ?_⟩
    rw [homogeneousComponent_eq_zero t p (by omega)]
    exact Ideal.zero_mem _
  change good D p at hgood
  have H := hgood.2 d hd n hn
  rwa [homogeneousComponent_of_mem h, if_pos rfl] at H
end Q473Plus.Effect.Atlas.Query
