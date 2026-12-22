import Q473Plus.Effect.SegreBetti
import Q473Plus.Effect.ChartCompletePair
import Q473Plus.Effect.ChartSegreRecover
import Q473Plus.Effect.ChartSegreMinors
import Q473Plus.Effect.ChartNormalQuery
import Q473Plus.Effect.ChartFormulaHom
namespace Q473Plus.Effect.RankTables
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
structure MatrixChart (m : ℕ) where
  a : ℕ
  b : ℕ
  n : ℕ
  p : ℕ
  s : ℕ
  h : ℕ
  q : ℕ
  t : ℕ
  slots : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p
  ma : Fin a → Formula ℕ (Fin (embeddingRank m))
  mb : Fin b → Formula ℕ (Fin n)
  idx : Fin n ≃ TripleIndex (embeddingRank m)
  test : Query ℕ (Fin p)
  deg : Fin s → ℕ
  coeff : (Σ i, Fin (deg i) → Fin (embeddingRank m)) ≃ Fin h

namespace MatrixChart
variable {m : ℕ} (C : MatrixChart m)
def left (i j : Fin C.a) := C.slots (.inl (i,j))
def right (i j : Fin C.b) := C.slots (.inr (i,j))
def data : SegreData m :=
  ⟨C.p,C.a,C.b,C.s,C.h,C.n,C.idx,chartFormula 0 C.ma C.left,
    chartFormula 0 C.mb C.right,C.deg,C.coeff,
    .both C.test (.both (chartNormalQuery 0 C.ma C.left C.q)
      (chartNormalQuery 0 C.mb C.right C.t))⟩
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
structure Valid where
  d : ℕ
  e : ℕ
  A : (Fin C.a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin (embeddingRank m)) Ω d)
  B : (Fin C.b → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin C.n) Ω e)
  ba : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
    ((C.ma i).poly (algebraMap k Ω ∘ c)) = (A (Pi.single i 1)).val
  bb : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
    ((C.mb i).poly (algebraMap k Ω ∘ c)) = (B (Pi.single i 1)).val
  good : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin C.n) Ω) → Prop
  stable : ∀ P Q, good P Q → ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
    good (Ideal.map (framePull 1 f).toRingHom P)
      (Ideal.map (framePull 1 (segreChange C.idx f)).toRingHom Q)
  size : ∀ P Q, good P Q →
    finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin (embeddingRank m)) Ω d) + C.q = C.a ∧
    finrank Ω ↥(Q.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin C.n) Ω e) + C.t = C.b ∧
    (degreeSpan P d).radical = P ∧ (degreeSpan Q e).radical = Q
  spec : ∀ x : Fin C.p → Ω, holds c C.test x ↔
    good (coneIdeal c C.data.eqX x) (coneIdeal c C.data.graph x)
  minors : ∀ P Q, good P Q → ∀ z ∈ zeroLocus Ω Q,
    let Z := fun i j k => z (0,C.idx.symm (i,j,k))
    ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k

set_option maxHeartbeats 4000000 in
theorem Valid.pair {C : MatrixChart m} {c : ℕ → k} (V : C.Valid (Ω := Ω) c) :
    let P := coneIdeal (Ω := Ω) c C.data.eqX
    let G := coneIdeal (Ω := Ω) c C.data.hilbert.eqG
    (∀ u v, holds c C.data.chart u → holds c C.data.chart v → P u = P v → G u = G v → u = v) ∧
    (∀ u, holds c C.data.chart u → ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
      ∃ v, holds c C.data.chart v ∧ P v = Ideal.map (framePull 1 f).toRingHom (P u) ∧
        G v = Ideal.map (framePull 3 f).toRingHom (G u)) := by
  refine chart_complete_pair c 0 C.slots C.ma C.mb V.A V.B V.ba V.bb
    (firstChartCode (q := C.q)) firstChartCode_injective
    (firstChartCode (q := C.t)) firstChartCode_injective C.idx C.data.chart
    V.good V.stable V.size ?_ ?_
  · intro x
    exact and_congr (V.spec x) (and_congr
      (chartNormalQuery_spec c 0 C.ma C.left C.q x V.A V.ba)
      (chartNormalQuery_spec c 0 C.mb C.right C.t x V.B V.bb))
  · intro x hx
    apply chartSegreRecover c 0 C.data.graph C.idx x
    intro z hz
    exact chart_segre_minors z C.idx (V.minors _ _ hx z hz)
end MatrixChart
end Q473Plus.Effect.RankTables
