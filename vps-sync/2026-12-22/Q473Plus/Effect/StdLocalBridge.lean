import Q473Plus.Effect.StdJacobianCriterion
import Q473Plus.Effect.StdLocalRadical
import Q473Plus.Effect.StdHilbertLift
import Q473Plus.Effect.StdPureSaturated
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {r t : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra
def puncturedReduced (T : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) : Prop :=
  ∀ z ∈ zeroLocus Ω T, z ≠ 0 → ∀ f ∈ T.radical,
    ∃ s, eval z s ≠ 0 ∧ s * f ∈ T

structure SmoothCriterion (Ω : Type) [Field Ω] : Prop where
  forward : ∀ {r t m : ℕ} (F : Fin t → MvPolynomial (Fin 1 × Fin r) Ω), m < r →
    let T := Ideal.span (Set.range F)
    localJacobianCriterion F m →
    puncturedReduced T ∧ (T.radical.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω) → (∃ j, X j ∉ T.radical) → pureCone T.radical (r-m))
  backward : ∀ {r t m : ℕ} (F : Fin t → MvPolynomial (Fin 1 × Fin r) Ω), m < r →
    let T := Ideal.span (Set.range F)
    puncturedReduced T → pureCone T.radical (r-m) → gradientBound T.radical m →
    localJacobianCriterion F m

theorem lift_to_cut (ref : SmoothCriterion Ω)
    (F : Fin t → MvPolynomial (Fin 1 × Fin r) Ω) {m d q : ℕ} (hm : m < r)
    (H : ℕ → ℕ) (hq : H d = q)
    (lift : ∃ U, HilbertLift (Ideal.span (Set.range F)) U d H)
    (jac : localJacobianCriterion F m) :
    let P := (Ideal.span (Set.range F)).radical
    Cut P d q ∧ hilbertTail P d H ∧ pureCone P (r-m) := by
  intro P
  obtain ⟨U,h⟩ := lift
  obtain ⟨red,pure⟩ := ref.forward F hm jac
  have hr : reducedOnCharts (Ideal.span (Set.range F)) := local_radical_power _ red
  obtain ⟨a,b⟩ := hilbertLift_cut h hr hq
  refine ⟨a,b,pure a.2.2.1 ?_⟩
  rw [hilbertLift_eq h hr]
  by_contra! all
  have one : (1 : MvPolynomial (Fin 1 × Fin r) Ω) ∈ U :=
    h.saturated 1 (fun j => ⟨1,by simpa using all j⟩)
  exact h.proper (Ideal.eq_top_of_isUnit_mem _ one isUnit_one)

theorem cut_to_lift (ref : SmoothCriterion Ω)
    (F : Fin t → MvPolynomial (Fin 1 × Fin r) Ω) {m d q : ℕ} (hm : m < r)
    (H : ℕ → ℕ) :
    let T := Ideal.span (Set.range F)
    let P := T.radical
    T = degreeSpan P d → Cut P d q → hilbertTail P d H → pureCone P (r-m) →
    gradientBound P m → (∃ U, HilbertLift T U d H) ∧ localJacobianCriterion F m := by
  intro T P rows h tail pure grad
  obtain ⟨proper,rad,hom,_,trunc⟩ := h
  refine ⟨⟨P,proper,hom,tail,rows,?_,pureCone_saturated P pure (Nat.sub_pos_of_lt hm) rad⟩,
    ref.backward F hm ?_ pure grad⟩
  · intro n hn f hf hd
    rw [rows]
    exact trunc n hn f hf hd
  intro z hz ne f hf
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! all
    exact ne (funext all)
  refine ⟨X j ^ d,by simp [hj],?_⟩
  change X j ^ d * f ∈ T
  rw [rows]
  exact chart_power_all P d hom trunc f hf j
end Q473Plus.Effect.RankTables.StandardChart


