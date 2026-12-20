import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open AlgebraicGeometry
variable {K : Type} [Field K]

theorem fork_size {G : GeometricFamily K} [IrreducibleSpace G.B]
    (a : Ranked K) (same : a.family = G) (ha : AtlasLocal a)
    (p : a.rank = size G)
    (U : G.X.Opens) (V : G.B.Opens) (ne : (V : Set G.B).Nonempty)
    {D : ℕ} (dim : topologicalKrullDim G.B ≤ D) (hd : D < a.d)
    (b c : Ranked K)
    (hb : b.family = G.closedRebase ⟨(V : Set G.B)ᶜ,V.isOpen.isClosed_compl⟩)
    (hc : c.family = G.overHitComplement U V)
    (db : b.d = D) (dc : c.d = D+1) (rb : b.r = a.r) (rc : c.r < a.r) :
    Good b.family ∧ (size b.family).1 ≤ (size G).1 ∧
      (size b.family).2 < (size G).2 ∧ Good c.family ∧
      (size c.family).1 < (size G).1 := by
  obtain ⟨tb,tc⟩ := atlasLocalFork ha G same U V ne dim hb hc db dc
  obtain ⟨br,bd⟩ := least b rfl tb
  have cr := (least c rfl tc).1
  rw [← p]
  exact ⟨⟨b,rfl,tb⟩,br.trans rb.le,lt_of_le_of_lt (bd.trans db.le) hd,
    ⟨c,rfl,tc⟩,lt_of_le_of_lt cr rc⟩

#print axioms fork_size
end Q473Plus.Effect.FiniteProof.Strat22
