import Q473Plus.Effect.StdSaturate
import Q473Plus.Effect.StdNondegenerate
import Q473Plus.Effect.StdSegreTest
import Q473Plus.Effect.StdHilbertEquation
import Q473Plus.Effect.StdJacobianRank
import Q473Plus.Effect.StdNormalFacts

namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)

structure Raw where
  count : ℕ
  equations : Fin count → List (ℤ × (Fin S.matrix.p → ℕ))
  codimX : ℕ
  codimG : ℕ

variable (A : S.Raw)
def rawQuery : Query ℕ (Fin S.matrix.p) :=
  .both (stdHilbertQuery 0 A.equations)
   (.both (segreTest 0 S.matrix.data.graph S.matrix.idx)
    (.both (nondegenerateChart 0 S.matrix.data.eqX)
     (.both (stdJacobian 0 S.matrix.data.eqX A.codimX)
      (.both (stdJacobian 0 S.matrix.data.graph A.codimG) S.test))))

def rawChart : StandardChart m :=
  { S with test := standardSaturate (r := embeddingRank m) (n := graphWidth m) 0 S.d S.e S.q S.t S.matrix.slots (S.rawQuery A) }

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
def rawGood (hilb more : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop)
    (P : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω)) : Prop :=
  (Cut P S.d S.q ∧ Cut Q S.e S.t ∧ hilb P Q) ∧
  (∀ z ∈ zeroLocus Ω Q,
    let Z := fun i j k => z (0,S.matrix.idx.symm (i,j,k))
    ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k) ∧
  (∀ u : Fin (embeddingRank m) → Ω,
    (∑ j, u j • MvPolynomial.X ((0 : Fin 1), j)) ∈ P → ∀ i, u i = 0) ∧
  gradientBound P A.codimX ∧ gradientBound Q A.codimG ∧ more P Q

structure RawProof where
  hilb : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop
  more : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop
  stable : ∀ P Q, S.rawGood A hilb more P Q →
    ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
    S.rawGood A hilb more (Ideal.map (framePull 1 f).toRingHom P)
      (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q)
  hilbert : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    ((∀ i, aeval x ((A.equations i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0) ↔
      Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q ∧ Cut (coneIdeal c S.matrix.data.graph x) S.e S.t ∧
      hilb (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x))
  extra : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q →
    Cut (coneIdeal c S.matrix.data.graph x) S.e S.t →
    (holds c S.test x ↔ more (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x))

end Q473Plus.Effect.RankTables.StandardChart



