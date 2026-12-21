import Q473StrataSameQ
import AtlasPowerBase
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable def testedBaseOpen21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (n i : ℕ) (ok : atlasTest A a n i = true) : a.family.B.Opens :=
  ⟨inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0,
    ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1.preimage
      (inv (a.family.powers.q 0)).continuous⟩

theorem testedOpenGenericProjection21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (n i : ℕ) (ok : atlasTest A a n i = true)
    (ha : AtlasLocal a) (aff : IsAffineOpen (testedBaseOpen21 a A n i ok))
    [IsIntegral (testedBaseOpen21 a A n i ok)] :
    let U := testedBaseOpen21 a A n i ok
    let F := a.family.rebase U.ι
    (∀ y : ↥a.family.B, y ∈ U ↔
      inv (a.family.powers.q 0) y ∈ (atlasStage A a n i).V 0) ∧
    IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
    (∃ b : Ranked K, b.family = F ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b) ∧
    (∀ x : ↥(pullback (F.B.fromSpecStalk (genericPoint F.B)) F.π : Scheme.{0}),
      F.π (pullback.snd (F.B.fromSpecStalk (genericPoint F.B)) F.π x) = genericPoint F.B ∧
      Function.Bijective
        ((pullback.snd (F.B.fromSpecStalk (genericPoint F.B)) F.π).stalkMap x).hom) := by
  intro U F
  obtain ⟨b, e, hr, hd, hb⟩ := atlasBaseOpen a ha U aff
  refine ⟨?_, inferInstance, ⟨b,e,hr,hd,hb⟩, ?_⟩
  · intro y
    rfl
  · exact genericRebaseProjection21 F

#print axioms testedOpenGenericProjection21
end Q473Plus.Effect.FiniteProof
