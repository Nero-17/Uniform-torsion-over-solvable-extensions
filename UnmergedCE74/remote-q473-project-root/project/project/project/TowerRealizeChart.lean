import TowerRestrictionRealization
import TowerChartMultiplier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
theorem realize_chart_restriction {K P : Type} [Field K] [Algebra ℂ K]
    [AddCommGroup P] [Module ℂ P] (T : LocalCoefficients ℂ K P)
    (U : Type) [AddCommGroup U] [Module ℂ U]
    (F : P →ₗ[ℂ] MvPolynomial (Fin T.r) ℂ)
    (homogeneous : Submodule ℂ (MvPolynomial (Fin T.r) ℂ ⧸
      Ideal.span {(MvPolynomial.X T.o : MvPolynomial (Fin T.r) ℂ)}))
    (identify : homogeneous ≃ₗ[ℂ] U)
    (bounded : ∀ z, T.hyperplaneClass F z ∈ homogeneous)
    (local_data : ∀ i j, T.x i ≠ 0 → T.v i j ≠ 0 →
      ∃ d u : K, d ≠ 0 ∧ u / d ∈
        Algebra.adjoin ℂ (insert (T.v i j)⁻¹ (Set.range fun l => T.x l / T.x i)) ∧
      ∀ z, (T.a i j z : K) * d = (T.ratioEval i j (F z) : K) * u) :
    Nonempty (RestrictionRealization T U) := by
  refine ⟨⟨F, homogeneous, identify, bounded, ?_⟩⟩
  intro i j hi hj
  obtain ⟨d, u, hd, hr, he⟩ := local_data i j hi hj
  obtain ⟨c, hc⟩ := tower_chart_multiplier
    (Algebra.adjoin ℂ (insert (T.v i j)⁻¹ (Set.range fun l => T.x l / T.x i)))
    (fun z => T.a i j z) (fun z => T.ratioEval i j (F z)) d u hd he hr
  exact fun z => ⟨c, hc z⟩
end Q473Plus.Cad
