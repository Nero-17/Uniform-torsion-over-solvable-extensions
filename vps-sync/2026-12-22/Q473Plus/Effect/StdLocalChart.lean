import Q473Plus.Effect.StdSmoothModel
import Q473Plus.Effect.StdPureMove
import Q473Plus.Effect.StdLocalSmooth
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

def localQuery : Query ℕ (Fin S.matrix.p) :=
  .both (stdHilbertQuery 0 A.equations)
    (.both (segreTest 0 S.matrix.data.graph S.matrix.idx)
      (.both (nondegenerateChart 0 S.matrix.data.eqX)
        (.both (stdLocalSmooth 0 S.matrix.data.eqX A.codimX)
          (stdLocalSmooth 0 S.matrix.data.graph A.codimG))))

def localChart : StandardChart m :=
  { S with test := standardSaturate (r := embeddingRank m) (n := graphWidth m) 0 S.d S.e S.q S.t S.matrix.slots (S.localQuery A) }

def localGood (H G : ℕ → ℕ) :=
  S.rawGood (Ω := Ω) A (S.hilbertPair H G) (fun P Q => pureCone P (embeddingRank m - A.codimX) ∧ pureCone Q (graphWidth m - A.codimG))

theorem localSmooth_jacobian [Infinite Ω] (ref : HermannBound Ω) (hc : c 0 = 1)
    {p t r : ℕ} (g : Fin t → Formula (ℕ ⊕ Fin p) (Fin 1 × Fin r)) (b : ℕ) (x : Fin p → Ω)
    (h : holds c (stdLocalSmooth 0 g b) x) : holds c (stdJacobian 0 g b) x := by
  rw [stdLocalSmooth_spec ref c 0 hc] at h
  rw [stdJacobian_spec c 0 hc]
  intro u hu e
  obtain ⟨i,j,hi,_⟩ := h u hu e
  exact ⟨i,j,hi⟩

structure LocalProof where
  H : ℕ → ℕ
  G : ℕ → ℕ
  sound : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    (∀ i, aeval x ((A.equations i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0) →
    holds c (stdLocalSmooth 0 S.matrix.data.eqX A.codimX) x →
    holds c (stdLocalSmooth 0 S.matrix.data.graph A.codimG) x →
    (Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q ∧ Cut (coneIdeal c S.matrix.data.graph x) S.e S.t ∧
      S.hilbertPair H G (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x)) ∧
      pureCone (coneIdeal c S.matrix.data.eqX x) (embeddingRank m - A.codimX) ∧
      pureCone (coneIdeal c S.matrix.data.graph x) (graphWidth m - A.codimG)
  complete : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    S.localGood A H G (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x) →
    (∀ i, aeval x ((A.equations i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0) ∧
    holds c (stdLocalSmooth 0 S.matrix.data.eqX A.codimX) x ∧
    holds c (stdLocalSmooth 0 S.matrix.data.graph A.codimG) x
end Q473Plus.Effect.RankTables.StandardChart


