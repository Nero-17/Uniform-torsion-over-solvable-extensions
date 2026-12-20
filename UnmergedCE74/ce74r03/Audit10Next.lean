import ExactJoinEnd19Models
import TowerEnd24Cube
import MetricIsogenyLink

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman

theorem audit10_both_directions {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : coordinateCubeMinima24) (count : ℕ → ℕ → ℕ)
    (models : ∀ j : ProductEntry (2*g) d,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        B.dim = j.variety.dim ∧ fixedTableCoverage W.variety count d)
    {K : Type} [Field K] [NumberField K] (milne : MilneKInverse K)
    (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (ha : A.dim ≤ g) (hb : B.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    let bound := candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
      g (fourthTables (metricTables count) (2*g) d)
    ∃ (x : GroundMap A B) (y : GroundMap B A),
      Function.Surjective x.pts ∧ Finite x.pts.ker ∧ Nat.card x.pts.ker ≤ bound ∧
      Function.Surjective y.pts ∧ Finite y.pts.ker ∧ Nat.card y.pts.ker ≤ bound ∧
      ∀ p : ℕ, bound < p →
        (¬ p ∣ Nat.card x.pts.ker) ∧ (¬ p ∣ Nat.card y.pts.ker) := by
  intro bound
  obtain ⟨⟨x,hx,fx,lx⟩,⟨y,hy,fy,ly⟩⟩ :=
    (full_metric_models_end19 (g := g) (d := d) analytic ss
      (towerEnd24_cube_reference cube) count models).2 milne hd P ha hb f hf
  letI : Finite x.pts.ker := fx
  letI : Finite y.pts.ker := fy
  refine ⟨x,y,hx,fx,lx,hy,fy,ly,?_⟩
  intro p hp
  constructor
  · intro dvd
    exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos dvd).trans lx)) hp
  · intro dvd
    exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos dvd).trans ly)) hp

end Q473Plus.Effect.RankTables
