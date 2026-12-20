import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {m : ℕ}

theorem openTransfer (d : Ranked k) (V : d.family.B.Opens)
    (gi : GeometricallyIntegral d.family.π) (sd : SmoothOfRelativeDimension m d.family.π)
    (all : ∀ b, topologicalKrullDim ↥(d.family.π ⁻¹' {b}) < d.r) :
    GeometricallyIntegral (d.family.rebase V.ι).π ∧
    SmoothOfRelativeDimension m (d.family.rebase V.ι).π ∧
    ∀ b, topologicalKrullDim ↥((d.family.rebase V.ι).π ⁻¹' {b}) < d.r := by
  refine ⟨d.family.integralRebase V.ι,
    inferInstanceAs (SmoothOfRelativeDimension m (pullback.fst V.ι d.family.π)),?_⟩
  intro b
  let f : ↥((d.family.rebase V.ι).π ⁻¹' {b}) → ↥(d.family.π ⁻¹' {V.ι b}) := fun x =>
    ⟨pullback.snd V.ι d.family.π x.val,by
      change (pullback.snd V.ι d.family.π ≫ d.family.π) x.val = V.ι b
      rw [← pullback.condition]
      exact congrArg V.ι (show pullback.fst V.ι d.family.π x.val = b from x.property)⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact (pullback.snd V.ι d.family.π).isEmbedding.isInducing.comp IsInducing.subtypeVal
  exact lt_of_le_of_lt emb.topologicalKrullDim_le (all (V.ι b))

theorem atlasOpenTransfer (d : Ranked k) (hd : AtlasLocal d) (V : d.family.B.Opens)
    (aff : IsAffineOpen V)
    (gi : GeometricallyIntegral d.family.π) (sd : SmoothOfRelativeDimension m d.family.π)
    (all : ∀ b, topologicalKrullDim ↥(d.family.π ⁻¹' {b}) < d.r) :
    ∃ c : Ranked k, c.family = d.family.rebase V.ι ∧ c.r = d.r ∧ c.d = d.d ∧
      AtlasLocal c ∧ IsAffine c.family.B ∧ GeometricallyIntegral c.family.π ∧
      SmoothOfRelativeDimension m c.family.π ∧
      ∀ b, topologicalKrullDim ↥(c.family.π ⁻¹' {b}) < c.r := by
  obtain ⟨c,hc,hr,hD,reg⟩ := atlasBaseOpen d hd V aff
  haveI := reg.aff
  refine ⟨c,hc,hr,hD,⟨reg.good,reg.t,reg.π,reg.compact,inferInstance,
    reg.base,reg.total,reg.dim⟩,reg.aff,?_⟩
  rw [hc,hr]
  exact openTransfer d V gi sd all

#print axioms atlasOpenTransfer
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
