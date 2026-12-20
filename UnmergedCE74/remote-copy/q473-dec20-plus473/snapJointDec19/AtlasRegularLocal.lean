import AtlasBaseOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem AtlasRegular.toLocal {k : Type} [Field k] {a : Ranked k}
    (ha : AtlasRegular a) : AtlasLocal a := by
  have := ha.aff
  exact ⟨ha.good, ha.t, ha.π, ha.compact, inferInstance, ha.base, ha.total, ha.dim⟩

#print axioms AtlasRegular.toLocal
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
