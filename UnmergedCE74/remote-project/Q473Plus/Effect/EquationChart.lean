import Q473Plus.Effect.FixedChartBetti
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query
def divisorSlots (r s n : ℕ) :
    (Σ _i : Fin s, Fin n → Fin r) ≃ Fin (s * r^n) :=
  (Equiv.sigmaEquivProd (Fin s) (Fin n → Fin r)).trans
    ((Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv)

def equationChart (m d e n : ℕ) : StandardChart m where
  d := d
  e := e
  q := hilbertX m d
  t := hilbertG m e
  s := chartCount (embeddingRank m) n
  h := chartCount (embeddingRank m) n * embeddingRank m ^ n
  test := .both
    (chartNormalQuery 0 (chartStandard 0 (embeddingRank m) d)
      (fun i j => Fin.castAdd _ (finProdFinEquiv (i,j))) (hilbertX m d))
    (chartNormalQuery 0 (chartStandard 0 (graphWidth m) e)
      (fun i j => Fin.natAdd _ (finProdFinEquiv (i,j))) (hilbertG m e))
  deg := fun _ => n
  coeff := divisorSlots _ _ _
end Q473Plus.Effect.RankTables.StandardChart
