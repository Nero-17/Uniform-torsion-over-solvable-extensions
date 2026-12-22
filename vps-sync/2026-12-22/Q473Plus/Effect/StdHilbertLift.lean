import Q473Plus.Effect.StdRawHilbert
import Q473Plus.Effect.StdPureMove
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

structure HilbertLift (T U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (d : ℕ) (H : ℕ → ℕ) : Prop where
  proper : U ≠ ⊤
  hom : U.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω)
  tail : hilbertTail U d H
  rows : T = degreeSpan U d
  trunc : ∀ n ≥ d, ∀ f ∈ U, f.IsHomogeneous n → f ∈ T
  saturated : ∀ f, (∀ j, ∃ n : ℕ, X j ^ n * f ∈ U) → f ∈ U

def reducedOnCharts (T : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) : Prop :=
  ∀ f ∈ T.radical, ∀ j, ∃ n : ℕ, X j ^ n * f ∈ T

theorem hilbertLift_eq {T U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)}
    {d : ℕ} {H : ℕ → ℕ} (h : HilbertLift T U d H) (red : reducedOnCharts T) :
    T.radical = U := by
  have sub : T ≤ U := by
    rw [h.rows]
    exact Ideal.span_le.mpr fun _ ha => ha.1
  apply le_antisymm
  · intro f hf
    apply h.saturated
    intro j
    obtain ⟨n,hn⟩ := red f hf j
    exact ⟨n,sub hn⟩
  intro f hf
  rw [← sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro n _
  have hn := homogeneousComponent_mem_of_mem h.hom hf n
  by_cases he : n = 0
  · subst n
    rw [homogeneousComponent_zero] at hn ⊢
    by_cases hz : f.coeff 0 = 0
    · rw [hz,map_zero]; exact Ideal.zero_mem _
    exact (h.proper (Ideal.eq_top_of_isUnit_mem _ hn ((isUnit_iff_ne_zero.mpr hz).map C))).elim
  · refine ⟨d+1,h.trunc (n * (d+1)) ?_ _ (Ideal.pow_mem_of_mem _ hn _ (by omega)) ?_⟩
    · exact (Nat.le_succ d).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact IsHomogeneous.pow (homogeneousComponent_mem n f) (d+1)

theorem hilbertLift_cut {T U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)}
    {d q : ℕ} {H : ℕ → ℕ} (h : HilbertLift T U d H) (red : reducedOnCharts T)
    (hq : H d = q) : Cut T.radical d q ∧ hilbertTail T.radical d H := by
  have rad : T.radical.IsRadical := Ideal.radical_isRadical _
  rw [hilbertLift_eq h red] at rad ⊢
  exact ⟨⟨h.proper,rad,h.hom,hq ▸ h.tail d le_rfl,by rw [← h.rows]; exact h.trunc⟩,h.tail⟩
end Q473Plus.Effect.RankTables.StandardChart

