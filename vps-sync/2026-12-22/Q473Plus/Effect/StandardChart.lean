import Q473Plus.Effect.MatrixChart
import Q473Plus.Effect.ChartStandard
import Q473Plus.Effect.ChartRadical
import Q473Plus.Effect.SliceChart
namespace Q473Plus.Effect.RankTables
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra

def graphWidth (m : ℕ) := embeddingRank m * (embeddingRank m * embeddingRank m)
def matrixWidth (m d e : ℕ) :=
  chartCount (embeddingRank m) d * chartCount (embeddingRank m) d +
    chartCount (graphWidth m) e * chartCount (graphWidth m) e

structure StandardChart (m : ℕ) where
  d : ℕ
  e : ℕ
  q : ℕ
  t : ℕ
  s : ℕ
  h : ℕ
  test : Query ℕ (Fin (matrixWidth m d e))
  deg : Fin s → ℕ
  coeff : (Σ i, Fin (deg i) → Fin (embeddingRank m)) ≃ Fin h

namespace StandardChart
variable {m : ℕ} (S : StandardChart m)
def matrix : MatrixChart m where
  a := chartCount (embeddingRank m) S.d
  b := chartCount (graphWidth m) S.e
  n := graphWidth m
  p := matrixWidth m S.d S.e
  s := S.s
  h := S.h
  q := S.q
  t := S.t
  slots := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  ma := chartStandard 0 (embeddingRank m) S.d
  mb := chartStandard 0 (graphWidth m) S.e
  idx := ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).symm
  test := S.test
  deg := S.deg
  coeff := S.coeff

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
def Cut {r : ℕ} (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d q : ℕ) : Prop :=
  I ≠ ⊤ ∧ I.IsRadical ∧ I.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω) ∧
  finrank Ω ↥(I.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q = chartCount r d ∧
  ∀ n ≥ d, ∀ f ∈ I, f.IsHomogeneous n → f ∈ degreeSpan I d

structure Model where
  good : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop
  stable : ∀ P Q, good P Q → ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
    good (Ideal.map (framePull 1 f).toRingHom P)
      (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q)
  size : ∀ P Q, good P Q → Cut P S.d S.q ∧ Cut Q S.e S.t
  spec : ∀ x : Fin S.matrix.p → Ω, holds c S.test x ↔
    good (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x)
  minors : ∀ P Q, good P Q → ∀ z ∈ zeroLocus Ω Q,
    let Z := fun i j k => z (0,S.matrix.idx.symm (i,j,k))
    ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k

set_option maxHeartbeats 4000000 in
theorem certified (hc : c 0 = 1) (M : S.Model (Ω := Ω) c) :
    Nonempty (S.matrix.Valid (Ω := Ω) c) ∧
    ∀ x : Fin S.matrix.p → Ω, holds c S.matrix.data.chart x → ∀ j,
      (equations (familyCoeff c x) (normalizedEquations (.inl 0)
        (fun i => (S.matrix.data.eqX i).recode Formula.coeff (fun z => .var z.2)) j)).IsRadical := by
  obtain ⟨A,ba⟩ := chart_standard_basis (Ω := Ω) c 0 hc (embeddingRank m) S.d
  obtain ⟨B,bb⟩ := chart_standard_basis (Ω := Ω) c 0 hc (graphWidth m) S.e
  constructor
  · refine ⟨⟨S.d,S.e,A,B,ba,bb,M.good,M.stable,?_,M.spec,M.minors⟩⟩
    intro P Q h
    obtain ⟨⟨p,r,i,f,u⟩,⟨q,s,j,g,v⟩⟩ := M.size P Q h
    exact ⟨f,g,chart_radical P S.d p r i u,chart_radical Q S.e q s j v⟩
  · intro x hx
    have good := (M.spec x).mp hx.1
    exact slice_chart c 0 hc S.matrix.ma S.matrix.left x A ba (q := S.q) hx.2.1
      (M.size _ _ good).1.2.2.2.2
end StandardChart
end Q473Plus.Effect.RankTables
