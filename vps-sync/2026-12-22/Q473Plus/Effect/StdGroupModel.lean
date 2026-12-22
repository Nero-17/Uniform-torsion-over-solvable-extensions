import Q473Plus.Effect.StdGroupMove
import Q473Plus.Effect.StdPairBridge
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

def withGroup (D : ℕ) : StandardChart m :=
  { S with test := .both S.test (groupDataQuery 0 S.matrix.data.eqX S.matrix.data.graph S.matrix.idx D) }

set_option maxHeartbeats 2000000 in
def groupModel (D : ℕ) (M : S.Model (Ω := Ω) c) : (S.withGroup D).Model (Ω := Ω) c where
  good P Q := M.good P Q ∧ groupData S.matrix.idx D P Q
  stable := by
    intro P Q h f
    obtain ⟨a,b⟩ := M.size P Q h.1
    exact ⟨M.stable P Q h.1 f,groupData_move S.matrix.idx P Q a.2.2.1 b.2.2.1 f h.2⟩
  size := fun P Q h => M.size P Q h.1
  minors := fun P Q h => M.minors P Q h.1
  spec := fun x => and_congr (M.spec x)
    (groupDataQuery_spec c 0 S.matrix.data.eqX S.matrix.data.graph S.matrix.idx D x)

def abelianGraphModel (A : S.Raw) (D : ℕ) (hc : c 0 = 1) (ref : HermannBound Ω)
    (jac : SmoothCriterion Ω) (B : S.HilbertEquations (Ω := Ω) A c) :
    ((S.localChart A).withGroup D).Model (Ω := Ω) c :=
  (S.localChart A).groupModel c D
    (S.localModel A c hc ref (S.localProofOfEquations A c hc ref jac B))
end Q473Plus.Effect.RankTables.StandardChart

