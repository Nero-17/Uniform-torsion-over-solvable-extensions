import SamplesSeedRankExact
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]

theorem fixedPrefixLastEmbedding91 {X : Type} {m : ℕ}
    (points : Fin m ↪ X) (family : GeometricFamily K)
    (b : Spec (CommRingCat.of K) ⟶ family.B)
    (last : family.points b → X)
    (hit : ∀ j, points j ∈ Set.range last) :
    ∃ e : Fin m ↪ family.points b, ∀ j, last (e j) = points j := by
  have lift : ∀ j, ∃ z : family.points b, last z = points j := hit
  choose f hf using lift
  have inj : Function.Injective f := by
    intro j k h
    exact points.injective ((hf j).symm.trans ((congrArg last h).trans (hf k)))
  exact ⟨⟨f, inj⟩, hf⟩

theorem fixedPrefixLastOccurs91 {X : Type} {m : ℕ}
    (points : Fin m ↪ X) (family : GeometricFamily K)
    (b : Spec (CommRingCat.of K) ⟶ family.B) (hb : family.valid b)
    (last : family.points b → X)
    (hit : ∀ j, points j ∈ Set.range last) : family.occurs m := by
  obtain ⟨e, _⟩ := fixedPrefixLastEmbedding91 points family b last hit
  exact ⟨b, hb, ⟨e⟩⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
