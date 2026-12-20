import TowerEnd24Stabilizer
import MetricMarkingFixed

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem cMark_common_field (B : BinaryProduct X X)
    (P : BinaryProduct B.variety B.variety) (N : ℕ)
    {H : Type} [AddCommGroup H]
    (m : H ≃+ ↥(division P.variety.Points N))
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ metricLevelStabilizer X N ↔ ∀ w, σ • (m w).val = (m w).val := by
  rw [← tower24_fourth_stabilizer B P N]
  exact metric_marking_fixed P.variety N m σ

theorem cMark_level_descent (N : ℕ) {H : Type} [AddCommGroup H]
    (α : H ≃+ ↥(division X.Points N))
    (p q : ↥(division X.Points N) ≃+ ↥(division X.Points N))
    (hp : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      σ • x.val = y.val → σ • (p x).val = (p y).val)
    (hq : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      σ • x.val = y.val → σ • (q x).val = (q y).val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (p (α w)).val = (q (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points N)),
      f (σ • x.val) = σ • f x.val := by
  intro σ x
  obtain ⟨z, rfl⟩ := p.surjective x
  have transport (u : ↥(division X.Points N)) : f (p u).val = (q u).val := by
    obtain ⟨w, rfl⟩ := α.surjective u
    exact marked w
  let y : ↥(division X.Points N) := ⟨σ • z.val, by
    change N • (σ • z.val) = 0
    rw [smul_comm, show N • z.val = 0 from z.property, smul_zero]⟩
  rw [hp σ z y rfl, transport y, transport z, hq σ z y rfl]

#print axioms cMark_common_field
#print axioms cMark_level_descent
end Q473Plus.Effect.RankTables
