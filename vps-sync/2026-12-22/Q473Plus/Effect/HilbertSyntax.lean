import Q473Plus.Effect.CanonicalSize
namespace Q473Plus.Effect.RankTables
open Atlas

def embeddingRank (m : ℕ) := (2 * level m)^(4*m)
def markedWidth (m n : ℕ) := n + (4*m+4*m+1) * embeddingRank m

structure HilbertSyntax (m : ℕ) where
  n : ℕ
  l : ℕ
  t : ℕ
  s : ℕ
  b : ℕ
  eqX : Fin l → Formula (ℕ ⊕ Fin n) (Fin 1 × Fin (embeddingRank m))
  eqG : Fin t → Formula (ℕ ⊕ Fin n) (Fin 3 × Fin (embeddingRank m))
  divisors : Fin s → Formula (ℕ ⊕ (Fin b ⊕ Fin (markedWidth m n))) (Fin (embeddingRank m))
  divisorChart : Query ℕ (Fin b ⊕ Fin (markedWidth m n))
  chart : Query ℕ (Fin n)

namespace HilbertSyntax
variable {m : ℕ} (D : HilbertSyntax m)

def layout : Fin D.n ⊕ (Fin (4*m+4*m+1) × Fin (embeddingRank m)) ≃ Fin (markedWidth m D.n) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def mark (i : Fin (4*m+4*m)) (j : Fin (embeddingRank m)) := D.layout (Sum.inr (i.succ,j))
def origin (j : Fin (embeddingRank m)) := D.layout (Sum.inr (0,j))
def ambient (i : Fin D.l) :=
  (D.eqX i).recode (Formula.coeff ∘ Sum.map id (D.layout ∘ Sum.inl)) Formula.var
def lawGraph (i : Fin D.t) :=
  (D.eqG i).recode (Formula.coeff ∘ Sum.map id (D.layout ∘ Sum.inl)) Formula.var
def valid : Query ℕ (Fin (markedWidth m D.n)) :=
  let indices : Fin (4*m+4*m) × Fin (embeddingRank m) × Fin (embeddingRank m) ≃
      Fin ((4*m+4*m) * (embeddingRank m * embeddingRank m)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  Query.both (Query.rename (D.layout ∘ Sum.inl) D.chart)
    (Query.polarizedFamily 0 m id indices D.mark D.origin (Query.coneQuery 0 D.ambient)
      (Query.coneQuery 0 D.lawGraph)
      (fun i => (D.ambient i).recode Formula.coeff (fun j => .var j.2)) D.divisors D.divisorChart)

def orbit : Query ℕ (Fin (markedWidth m D.n) ⊕ Fin (markedWidth m D.n)) :=
  Query.unitExists 0 (embeddingRank m)
    (Query.guardedAction D.valid (Fin.cons D.origin D.mark) 0
      (Query.familyAction D.valid 0 (Query.coneQuery 0 D.ambient) (Query.coneQuery 0 D.lawGraph)))

def test (solve : Query ℕ Empty → Bool) := Query.checkOrbit solve 0 D.valid D.orbit
end HilbertSyntax
end Q473Plus.Effect.RankTables
