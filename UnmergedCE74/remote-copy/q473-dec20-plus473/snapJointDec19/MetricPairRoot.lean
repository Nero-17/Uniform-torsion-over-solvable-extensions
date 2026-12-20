import MetricActualGroundDegree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
theorem metric_pair_root {K : Type} [Field K] [NumberField K] (X : AbelianVariety K) (N : ℕ)
    (L : IntermediateField K (AlgebraicClosure K))
    (eq : L.fixingSubgroup = (metricLevelStabilizer X N :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    (e : X.Points → X.Points → AlgebraicClosure K)
    (nat : ∀ (a : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      e (a • x.val) (a • y.val) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (e x.val y.val))
    (x y : ↥(division X.Points N)) (hz : IsPrimitiveRoot (e x.val y.val) N) :
    ∃ z : L, IsPrimitiveRoot z N ∧ z.val = e x.val y.val := by
  have fixed : ∀ a ∈ L.fixingSubgroup, a (e x.val y.val) = e x.val y.val := by
    intro a ha
    rw [eq] at ha
    let g : Field.absoluteGaloisGroup K := a
    have hg : g ∈ metricLevelStabilizer X N := ha
    have h := nat g x y
    rw [hg x,hg y] at h
    exact h.symm
  have hm := (IntermediateField.mem_fixedField_iff L.fixingSubgroup (e x.val y.val)).2 fixed
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hm
  let z : L := ⟨e x.val y.val,hm⟩
  have he : algebraMap L (AlgebraicClosure K) z = e x.val y.val := rfl
  refine ⟨z,?_,rfl⟩
  constructor
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow,map_one,he,hz.pow_eq_one]
  · intro m hm'
    apply hz.dvd_of_pow_eq_one m
    rw [← he,← map_pow,hm',map_one]
end Q473Plus.Effect.RankTables
