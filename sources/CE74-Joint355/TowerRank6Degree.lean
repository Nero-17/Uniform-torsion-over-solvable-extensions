import Q473Plus.Effect.BothIsogenies
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport Q473.Polar Coleman Matrix

/-- Use the catalogue for X × Y directly, without choosing a marked power. -/
theorem tower_catalog_ground_degree {g d rankCap : ℕ}
    (analytic : GeometricUniformisation) (cube : CubeMinimaReference)
    (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*g) d, ∃ k ≤ rankCap,
      ∃ D : Coordinates (1 : groundOrder j.variety) k,
        regularCoefficients D ∈ catalog k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K) (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (ha : A.dim ≤ g) (hb : B.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ max 1 (candidateBound rankCap g catalog) := by
  have hP : P.variety.dim ≤ 2*g := by rw [P.dim]; omega
  obtain ⟨k,hk,D,mem,nd⟩ := coverage ⟨K,P.variety,hP,hd⟩
  let l := GroundFactor.left P
  let r := GroundFactor.right P
  obtain ⟨v,hv,hw⟩ := k_inverse_both K milne f hf
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 P.variety
  obtain ⟨z,hz,onto,fin,hcard⟩ := candidate_degree l.idem r.idem D _ hk
    catalog mem nd (volume_of_cube cube k)
    (l.embed r f) (r.embed l v) (Nat.card f.pts.ker) Nat.card_pos
    (l.corner r f) (l.inverse r f v _ hv) (r.corner l v) (r.inverse l v f _ hw)
    ha (l.projected analytic) (P.variety.divisible_of_uniformisation ι u)
  obtain ⟨t,ht,hfin,hsize⟩ := l.extract r z hz onto fin
  exact ⟨t,ht,hfin,hsize.trans (hcard.trans (le_max_right _ _))⟩
end Q473Plus.Effect.RankTables
