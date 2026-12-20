import MetricMarkingFixed
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] (X : AbelianVariety K) (N : ℕ)

theorem metric_level_index [Finite ↥(division X.Points N)] :
    (metricLevelStabilizer X N).FiniteIndex ∧
    (metricLevelStabilizer X N).index ≤
      Nat.card ↥(division X.Points N) ^ Nat.card ↥(division X.Points N) := by
  classical
  let T := ↥(division X.Points N)
  let Γ := metricLevelStabilizer X N
  let act : (Field.absoluteGaloisGroup K ⧸ Γ) → T → T := fun a x =>
    ⟨a.out • x.val, by
      change N • (a.out • x.val) = 0
      rw [← smul_comm,show N • x.val = 0 from x.property,smul_zero]⟩
  have inj : Function.Injective act := by
    intro a b h
    have ha : a.out⁻¹ * b.out ∈ Γ := by
      intro x
      have eq : a.out • x.val = b.out • x.val := congrArg Subtype.val (congrFun h x)
      rw [mul_smul,← eq,inv_smul_smul]
    exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr ha).trans (Quotient.out_eq b))
  letI : Finite (Field.absoluteGaloisGroup K ⧸ Γ) := Finite.of_injective act inj
  have bound := Nat.card_le_card_of_injective act inj
  rw [Nat.card_fun] at bound
  exact ⟨⟨Nat.card_pos.ne'⟩,bound⟩

#print axioms metric_level_index
end Q473Plus.Effect.RankTables
