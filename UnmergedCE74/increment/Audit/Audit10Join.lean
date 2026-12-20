import MetricIsogenyLink

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport
open Q473.Polar Coleman Matrix

theorem audit10_marked_ground_degree (ss : GroundSemisimplicity)
    (analytic : GeometricUniformisation) (cube : CubeMinimaReference)
    (count : ℕ → ℕ → ℕ) {g d : ℕ} {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (hP : P.variety.dim ≤ 2*g) (ha : A.dim ≤ g)
    {C : AbelianVariety K} (hC : C.dim = P.variety.dim)
    (U : BinaryProduct P.variety C) (W : FinitePower U.variety 4)
    (hm : 0 < W.variety.dim)
    {T : Type} [AddCommGroup T]
    (r : ↥(groundOrder W.variety) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*W.variety.dim) → ℤ)) (inj : Function.Injective r)
    (data : markedHomology W.variety (count W.variety.dim d))
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    let bound := candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
      g (fourthTables (metricTables count) (2*g) d)
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ bound ∧
      ∀ p : ℕ, bound < p → ¬ p ∣ Nat.card t.pts.ker := by
  intro bound
  have covered := fixed_table_join W.variety hm count d r b inj data
  obtain ⟨t, surj, fin, le⟩ :=
    fixed_table_isogeny_degree ss analytic cube count milne P hP ha hC U W covered f hf
  letI : Finite t.pts.ker := fin
  refine ⟨t, surj, fin, le, ?_⟩
  intro p hp dvd
  exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos dvd).trans le)) hp

end Q473Plus.Effect.RankTables
