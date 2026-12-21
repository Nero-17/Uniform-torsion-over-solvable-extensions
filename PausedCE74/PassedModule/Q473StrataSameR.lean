import AtlasRegularLocal
import AtlasPowerBase
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable def testedBaseOpen21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (n i : ℕ) (ok : atlasTest A a n i = true) : a.family.B.Opens :=
  ⟨inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0,
    ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1.preimage
      (inv (a.family.powers.q 0)).continuous⟩

end Q473Plus.Effect.FiniteProof
