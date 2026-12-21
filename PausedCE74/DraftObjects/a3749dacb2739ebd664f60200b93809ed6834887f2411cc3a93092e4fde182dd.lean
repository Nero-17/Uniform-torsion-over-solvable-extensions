import Audit08Next
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open Q473.Polar Coleman
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000

theorem audit10_actual_degree {K : Type} [Field K] [NumberField K]
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker]
    (milne : MilneKInverse K)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : coordinateCubeMinima24) (count : ℕ → ℕ → ℕ)
    (pp : ∀ {L : Type} [Field L] [NumberField L], AbelianVariety L → Prop) :
    let g := max A.dim B.dim
    let d := Module.finrank ℚ K
    (∀ j : ProductEntry (2*g) d, 0 < j.variety.dim →
      ∃ (C : AbelianVariety j.K) (_ : C.dim = j.variety.dim) (U : BinaryProduct j.variety C)
        (W : FinitePower U.variety 4), pp W.variety) →
    (∀ t : ProductEntry (8*(2*g)) d, 0 < t.variety.dim →
      pp t.variety → markedHomology t.variety (count t.variety.dim d)) →
    let bound := candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
      g (fourthTables (metricTables count) (2*g) d)
    ∃ (x : GroundMap A B) (y : GroundMap B A),
      Function.Surjective x.pts ∧ Finite x.pts.ker ∧ Nat.card x.pts.ker ≤ bound ∧
      Function.Surjective y.pts ∧ Finite y.pts.ker ∧ Nat.card y.pts.ker ≤ bound ∧
      ∀ p : ℕ, bound < p →
        (¬ p ∣ Nat.card x.pts.ker) ∧ (¬ p ∣ Nat.card y.pts.ker) := by
  intro g d zarhin marked bound
  obtain ⟨⟨x,hx,fx,lx,px⟩,⟨y,hy,fy,ly⟩⟩ :=
    (audit08_marked_models (g := g) (d := d) analytic ss cube count pp zarhin marked).2
      milne le_rfl P (le_max_left _ _) (le_max_right _ _) f hf
  letI : Finite y.pts.ker := fy
  refine ⟨x,y,hx,fx,lx,hy,fy,ly,?_⟩
  intro p hp
  refine ⟨px p hp, ?_⟩
  intro dvd
  exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos dvd).trans ly)) hp

end Q473Plus.Effect.RankTables
