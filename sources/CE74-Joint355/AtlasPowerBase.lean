import AtlasLocalClosed
import Q473Plus.Effect.RealizedBranch

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem Stage.atlasBase {k : Type} [Field k] {a : Ranked k} (ha : AtlasLocal a)
    {n : ℕ} (s : Stage a n) (h : s.Valid) :
    AtlasLocal (s.realizedBranch h none).val := by
  letI := h.irrBase
  obtain ⟨op, ne⟩ := h.op 0 (Nat.zero_le n)
  refine AtlasLocal.closed ha (a.residualBase s.V op) rfl ?_
  change topologicalKrullDim ↥((inv (a.family.powers.q 0) ⁻¹' s.V 0)ᶜ) < a.d.pred
  refine complement_dim_lt h.dim (op.preimage (inv (a.family.powers.q 0)).continuous) ?_
  obtain ⟨x, hx⟩ := ne
  refine ⟨a.family.powers.q 0 x, ?_⟩
  change inv (a.family.powers.q 0) (a.family.powers.q 0 x) ∈ s.V 0
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
  exact hx

#print axioms Stage.atlasBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

