import Q473Plus.Effect.StdMacBridge
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {Ω : Type} [Field Ω]

theorem macNecessary (r d : ℕ) (H : ℕ → ℕ)
    (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω)
    (h : ∃ U, HilbertLift (Ideal.span (Set.range (macRelation r d v))) U d H) :
    finrank Ω (Submodule.span Ω (Set.range (macProducts r d v))) + H (d+1) ≤ chartCount r (d+1) := by
  obtain ⟨U,lift⟩ := h
  have sub : Ideal.span (Set.range (macRelation r d v)) ≤ U := by
    rw [lift.rows]
    exact Ideal.span_le.mpr fun _ ha => ha.1
  have le : Submodule.span Ω (Set.range (macProducts r d v)) ≤
      U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) := by
    have mon (a : Fin (chartCount r d)) :
        monomial (macExp r d a) (1:Ω) ∈ homogeneousSubmodule (Fin 1 × Fin r) Ω d :=
      isHomogeneous_monomial _ (chartExpMap r d (chartExpEnum r d a)).property
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let a := (finProdFinEquiv.symm i : Fin (chartCount r d) × Fin r)
    change X (0,a.2) * macRelation r d v a.1 ∈ _
    refine ⟨U.mul_mem_left _ (sub (Ideal.subset_span ⟨a.1,rfl⟩)),?_⟩
    have h : macRelation r d v a.1 ∈ homogeneousSubmodule (Fin 1 × Fin r) Ω d :=
      Submodule.sub_mem _ (mon _) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mon j))
    rw [mul_comm]
    exact IsHomogeneous.mul h (isHomogeneous_X _ _)
  have step : U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) ≤
      homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) := inf_le_right
  obtain ⟨L,_⟩ := chart_monomial_basis (K := Ω) ((chartExpEnum r (d+1)).trans (chartExpMap r (d+1)))
  letI := Module.Finite.of_injective (L.symm.toLinearMap.comp (Submodule.inclusion step))
    (L.symm.injective.comp (Submodule.inclusion_injective step))
  exact (Nat.add_le_add_right (Submodule.finrank_mono le) _).trans_eq (lift.tail _ (Nat.le_succ _))

theorem macPersistence_of_sufficient (r d q : ℕ) (H : ℕ → ℕ)
    (B : ∀ v : Fin (chartCount r d) × Fin (chartCount r d) → Ω,
      (∃ D : Submodule Ω (Fin (chartCount r d) → Ω),
        chartNormal (firstChartCode (q := q)) D (fun i j => v (i,j))) →
      finrank Ω (Submodule.span Ω (Set.range (macProducts r d v))) + H (d+1) ≤ chartCount r (d+1) →
      ∃ U, HilbertLift (Ideal.span (Set.range (macRelation r d v))) U d H) :
    MacaulayPersistence Ω r d q H :=
  fun v h => ⟨B v h, macNecessary r d H v⟩
end Q473Plus.Effect.RankTables.StandardChart


