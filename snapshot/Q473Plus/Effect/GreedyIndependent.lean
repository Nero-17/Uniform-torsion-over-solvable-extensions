import Mathlib
namespace Q473Plus.Effect.RankTables
open Module
theorem greedy_independent {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (j : (Fin r → ℤ) →+ V) (inj : Function.Injective j)
    (finite : ∀ C : ℝ, {x | ‖j x‖ ≤ C}.Finite) :
    LinearIndependent ℝ (fun i : Fin r => j (Pi.single i 1)) := by
  let b : Fin r → V := fun i => j (Pi.single i 1)
  let J := j.toIntLinearMap
  have hi : LinearIndependent ℤ b := by
    simpa [Function.comp_def, Pi.basisFun_apply, J, b] using
      (Pi.basisFun ℤ (Fin r)).linearIndependent.map' J (LinearMap.ker_eq_bot.mpr inj)
  let L := Submodule.span ℤ (Set.range b)
  have sub : L ≤ LinearMap.range J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,rfl⟩
  have hd : DiscreteTopology L := by
    let S := j '' {x | ‖j x‖ ≤ 1}
    have hf : (S \ {0}).Finite := ((finite 1).image j).sdiff
    refine discreteTopology_iff_isOpen_singleton_zero.mpr
      ⟨Metric.ball 0 1 \ (S \ {0}), Metric.isOpen_ball.sdiff hf.isClosed, ?_⟩
    ext x
    change x.val ∈ Metric.ball (0 : V) 1 \ (S \ {0}) ↔ x = 0
    constructor
    · rintro ⟨hx,hn⟩
      by_contra ne
      apply hn
      obtain ⟨y,hy⟩ := sub x.property
      change j y = x.val at hy
      exact ⟨⟨y, by simpa [hy] using (show ‖x.val‖ ≤ 1 by simpa [Metric.mem_ball] using le_of_lt (Metric.mem_ball.mp hx)),hy⟩,
        fun h => ne (Subtype.ext h)⟩
    · rintro rfl
      simp
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    ((linearIndependent_iff_card_eq_finrank_span.mp hi).trans
      (Real.finrank_eq_int_finrank_of_discrete hd).symm)
end Q473Plus.Effect.RankTables
