import Q473Plus.Effect.ProjectiveSections
namespace Q473Plus.Effect.Atlas
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem algebraic_sections [Algebra.IsAlgebraic k K] : ProjectiveSections k K := by
  have hz : IsTranscendenceBasis k (0 : Fin 0 → K) := by
    apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    constructor
    · exact algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective
    · haveI : Algebra.IsIntegral k K := Algebra.IsAlgebraic.isIntegral
      haveI : Algebra.IsIntegral (Algebra.adjoin k (Set.range (0 : Fin 0 → K))) K := by
        apply Algebra.IsIntegral.tower_top (R := k)
      exact Algebra.IsIntegral.isAlgebraic
  refine ProjectiveSections.ofCharts (0 : Fin 0 → K) hz (m := 1) (by decide)
    (fun _ => 1) one_ne_zero (fun i => Fin.elim0 i) (fun _ : Fin 1 => 1)
    ⟨0,one_ne_zero⟩ (fun _ _ => 1) (fun _ (_ : Fin 1) => 1) ?_ ?_ ?_
  · intros; simp
  · intros; exact ⟨one_mem _,one_mem _⟩
  · intro b _ i j _ _
    refine ⟨0,fun _ => 1,fun _ => zero_mem _,fun _ => one_mem _,?_⟩
    intro l
    simp
end Q473Plus.Effect.Atlas
