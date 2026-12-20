import MetricActualField
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables

theorem metric_field_tower {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
    (N r d : ℕ) [NeZero N] [Finite ↥(division X.Points N)]
    (e : ↥(division X.Points N) ≃ (Fin r → ZMod N))
    (hK : Module.finrank ℚ K ≤ d)
    (h : ∀ x : ↥(division X.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val}) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      L.fixingSubgroup = (metricLevelStabilizer X N :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∧
      ∀ (k : Type) [Field k] [NumberField k] [Algebra k ↥L],
        FiniteDimensional k ↥L ∧ Module.finrank k ↥L ≤ d*((N^r)^(N^r)) := by
  obtain ⟨L,fin,eq,hL⟩ := metric_actual_field X N h
  letI := fin
  letI : NumberField ↥L := NumberField.of_module_finite K ↥L
  refine ⟨L,fin,eq,?_⟩
  intro k _ _ _
  letI : FiniteDimensional k ↥L := Module.Finite.of_restrictScalars_finite ℚ k ↥L
  refine ⟨inferInstance,metric_marked_degree_tower hK ?_⟩
  have hc : Nat.card ↥(division X.Points N) = N^r := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hc] at hL
  exact hL

#print axioms metric_field_tower
end Q473Plus.Effect.RankTables
