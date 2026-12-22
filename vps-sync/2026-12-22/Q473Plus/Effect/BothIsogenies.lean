import Q473Plus.Effect.MarkedIsogeny
import Q473Plus.Effect.CubeTorsion
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport

open Q473.Polar Coleman Matrix
theorem marked_isogeny_both (ss : GroundSemisimplicity) (analytic : GeometricUniformisation)
    (cube : CubeMinimaReference)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    {g d : ℕ} {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K) (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (ha : A.dim ≤ g) (hb : B.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d)) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d)) := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  have hP : P.variety.dim ≤ 2*g := by rw [P.dim]; omega
  constructor
  · exact marked_isogeny_degree ss analytic cube count positive milne hd P hP ha f hf
  let j : ProductEntry (2*g) d := ⟨K,P.variety,hP,hd⟩
  have cov : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (T : AbelianVariety j.K) (U : BinaryProduct j.variety T)
        (W : FinitePower U.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
    apply all_metric_tables comparison ss count
    intro a b j hj
    obtain ⟨B,hB,P,W,data⟩ := positive a b j hj
    refine ⟨B,hB,P,W,?_⟩
    have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
    obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
    exact homology_tables comparison.integral hm L e hs count (d := b) hcard f inj adj tr res point polar
  obtain ⟨T,U,W,k,hk,D,mem,nd⟩ := cov _ _ j
  let common := (GroundFactor.left U).trans (GroundFactor.first W)
  let l := (GroundFactor.left P).trans common
  let r := (GroundFactor.right P).trans common
  obtain ⟨v,hv,hw⟩ := k_inverse_both K milne f hf
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 W.variety
  obtain ⟨z,hz,onto,fin,hcard⟩ := candidate_degree r.idem l.idem D _ hk
    (fourthTables (metricTables count) (2*g) d) mem nd (volume_of_cube cube k)
    (r.embed l v) (l.embed r f) (Nat.card f.pts.ker) Nat.card_pos
    (r.corner l v) (r.inverse l v f _ hw) (l.corner r f) (l.inverse r f v _ hv)
    hb (r.projected analytic) (W.variety.divisible_of_uniformisation ι u)
  obtain ⟨t,ht,hfin,hsize⟩ := r.extract l z hz onto fin
  exact ⟨t,ht,hfin,hsize.trans hcard⟩
end Q473Plus.Effect.RankTables
