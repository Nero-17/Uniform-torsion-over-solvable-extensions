import AtlasBaseOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem AtlasLocal.tower {k : Type} [Field k] {a : Ranked k} (ha : AtlasLocal a) (i : ℕ) :
    LocallyOfFiniteType (a.family.powers.q i ≫ a.family.t) ∧
    CompactSpace (a.family.powers.W i) ∧ LocallyOfFiniteType (a.family.powers.j i) := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  have stages : ∀ n, LocallyOfFiniteType (a.family.powers.q n) ∧
      CompactSpace (a.family.powers.W n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 a.family.B)), ha.compactBase⟩
    | succ n ih =>
      have := ih.1
      have := ih.2
      have hp : LocallyOfFiniteType (a.family.powers.p n) := by
        change LocallyOfFiniteType (pullback.fst (a.family.powers.q n) a.family.π)
        infer_instance
      exact ⟨inferInstanceAs (LocallyOfFiniteType (a.family.powers.p n ≫ a.family.powers.q n)),
        QuasiCompact.compactSpace_of_compactSpace (pullback.fst (a.family.powers.q n) a.family.π)⟩
  have := (stages i).1
  refine ⟨inferInstance, (stages i).2, ?_⟩
  change LocallyOfFiniteType (pullback.snd (a.family.powers.q i) a.family.π)
  infer_instance

#print axioms AtlasLocal.tower
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
