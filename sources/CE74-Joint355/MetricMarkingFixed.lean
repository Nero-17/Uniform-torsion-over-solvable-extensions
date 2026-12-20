import MetricGroundClasses
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] (X : AbelianVariety K) (N : ℕ)

def metricLevelStabilizer : Subgroup (Field.absoluteGaloisGroup K) where
  carrier := {a | ∀ x : ↥(division X.Points N), a • x.val = x.val}
  one_mem' := fun x => one_smul _ _
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul, hb x, ha x]
  inv_mem' := by
    intro a ha x
    exact (congrArg (fun y : X.Points => a⁻¹ • y) (ha x).symm).trans (inv_smul_smul a x.val)

theorem metric_marking_fixed {H : Type} [AddCommGroup H]
    (m : H ≃+ ↥(division X.Points N)) (a : Field.absoluteGaloisGroup K) :
    a ∈ metricLevelStabilizer X N ↔ ∀ w, a • (m w).val = (m w).val := by
  constructor
  · intro ha w
    exact ha (m w)
  · intro h x
    obtain ⟨w,rfl⟩ := m.surjective x
    exact h w

#print axioms metric_marking_fixed
end Q473Plus.Effect.RankTables
