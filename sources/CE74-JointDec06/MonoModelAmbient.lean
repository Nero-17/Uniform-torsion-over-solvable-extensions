import ExactJoinFinite19Output
import Q473Plus.Effect.ColemanCatalog
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem monoModelAmbient {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
      (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b)) :
    ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
      (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
  intro a b hab j
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  by_cases h : 0 < j.variety.dim
  · obtain ⟨B,hB,P,W,data⟩ := positive a b hab j h
    have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
    obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
    obtain ⟨k,hk,D,mem⟩ := homology_tables comparison.integral hm L e hs count
      (d := b) hcard f inj adj tr res point polar
    obtain ⟨le,hit,reg⟩ := fourth_tables comparison ss (fun m _ => 4*m^2)
      (metricTables count) hB P W (b := b) j.dimension D hk mem
    exact ⟨B,P,W,k,le,D,hit,reg⟩
  · have hz := Nat.eq_zero_of_not_pos h
    let geom := products_of_comparison comparison.integral
    obtain ⟨P⟩ := geom.prod j.variety j.variety
    obtain ⟨W⟩ := geom.power P.variety 4 (by decide)
    have hw : W.variety.dim = 0 := by rw [W.dim,P.dim,hz]
    obtain ⟨D,mem⟩ := zero_table comparison.integral W.variety hw
      (Coleman.shortCap W.variety.dim (count W.variety.dim b)^2)
      (Coleman.shortCap W.variety.dim (count W.variety.dim b)^3)
    obtain ⟨le,hit,reg⟩ := fourth_tables comparison ss (fun m _ => 4*m^2)
      (metricTables count) rfl P W (b := b) j.dimension D (Nat.zero_le _) mem
    exact ⟨j.variety,P,W,0,le,D,hit,reg⟩

#print axioms monoModelAmbient
end Q473Plus.Effect.RankTables
