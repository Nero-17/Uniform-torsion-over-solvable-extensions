import MetricLevelIndex
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables

theorem metric_standard_sum {T : Type} [AddCommGroup T] {r N : ℕ} [NeZero N]
    (m : (Fin r → ZMod N) ≃+ T) (t : T) :
    ∃ c : Fin r → ℕ, t = ∑ i, c i • m (Pi.single i 1) := by
  classical
  refine ⟨fun i => (m.symm t i).val, ?_⟩
  have h : (∑ i : Fin r, (m.symm t i).val • (Pi.single i 1 : Fin r → ZMod N)) = m.symm t := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  simpa only [map_sum, map_nsmul, AddEquiv.apply_symm_apply] using (congrArg m h).symm

theorem metric_fixed_coordinates {K : Type} [Field K] (X : AbelianVariety K) {N r : ℕ}
    [NeZero N] (m : (Fin r → ZMod N) ≃+ ↥(division X.Points N))
    (a : Field.absoluteGaloisGroup K) :
    a ∈ metricLevelStabilizer X N ↔
      ∀ i, a • (m (Pi.single i 1)).val = (m (Pi.single i 1)).val := by
  constructor
  · intro h i
    exact h _
  · intro h t
    obtain ⟨c,hc⟩ := metric_standard_sum m t
    rw [hc]
    have he : ((∑ i, c i • m (Pi.single i 1)) : ↥(division X.Points N)).val =
        ∑ i, c i • (m (Pi.single i 1)).val := by
      exact (map_sum (division X.Points N).subtype _ _).trans
        (Finset.sum_congr rfl (fun i _ => map_nsmul (division X.Points N).subtype _ _))
    rw [he,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_comm, h])

#print axioms metric_fixed_coordinates
end Q473Plus.Effect.RankTables

