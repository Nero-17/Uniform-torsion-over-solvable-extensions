import Q473StrataSameQ
import Q473StrataSameR
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def genericProjectionAtBase21 {K : Type} [Field K] (F : GeometricFamily K) (integral : IsIntegral F.B) : Prop :=
  letI : IsIntegral F.B := integral
  (∀ x : ↥(pullback (F.B.fromSpecStalk (genericPoint F.B)) F.π : Scheme.{0}),
      F.π (pullback.snd (F.B.fromSpecStalk (genericPoint F.B)) F.π x) = genericPoint F.B ∧
      Function.Bijective
        ((pullback.snd (F.B.fromSpecStalk (genericPoint F.B)) F.π).stalkMap x).hom)

theorem genericProjectionAtBaseProof21 {K : Type} [Field K] (F : GeometricFamily K) (integral : IsIntegral F.B) : genericProjectionAtBase21 F integral := by
  exact @genericRebaseProjection21 K _ F integral

theorem testedOpenGenericProjection21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (n i : ℕ) (ok : atlasTest A a n i = true)
    (ha : AtlasLocal a) (aff : IsAffineOpen (testedBaseOpen21 a A n i ok))
    [integral : IsIntegral (testedBaseOpen21 a A n i ok : Scheme.{0})] :
    let U := testedBaseOpen21 a A n i ok
    let F := a.family.rebase U.ι
    (∀ y : ↥a.family.B, y ∈ U ↔
      inv (a.family.powers.q 0) y ∈ (atlasStage A a n i).V 0) ∧
    IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
    (∃ b : Ranked K, b.family = F ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b) ∧
    genericProjectionAtBase21 F integral := by
  intro U F
  obtain ⟨b,e,hr,hd,hb⟩ := atlasBaseOpen a ha U aff
  refine ⟨fun _ => Iff.rfl, ?_, ⟨b,e,hr,hd,hb.toLocal⟩, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion (pullback.snd U.ι a.family.π))
  · exact genericProjectionAtBaseProof21 F integral

#print axioms testedOpenGenericProjection21
end Q473Plus.Effect.FiniteProof

