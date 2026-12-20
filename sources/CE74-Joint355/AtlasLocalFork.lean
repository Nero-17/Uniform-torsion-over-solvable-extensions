import AtlasLocalClosed
import AtlasLocalHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : Type} [Field k]

theorem atlasLocalFork {a b c : Ranked k} (ha : AtlasLocal a)
    (F : GeometricFamily k) (same : a.family = F)
    [IrreducibleSpace F.B] (U : F.X.Opens) (V : F.B.Opens)
    (ne : (V : Set F.B).Nonempty) {D : ℕ} (dim : topologicalKrullDim F.B ≤ D)
    (hb : b.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩)
    (hc : c.family = F.overHitComplement U V) (db : b.d = D) (dc : c.d = D+1) :
    AtlasLocal b ∧ AtlasLocal c := by
  subst F
  refine ⟨ha.closed _ hb ?_,ha.hit U V hc ?_⟩
  · rw [db]
    exact complement_dim_lt dim V.isOpen ne
  · rw [dc]
    exact lt_of_le_of_lt dim (Nat.cast_lt.mpr (Nat.lt_succ_self _))
#print axioms atlasLocalFork
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
