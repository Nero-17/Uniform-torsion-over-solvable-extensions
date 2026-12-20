import HilbertSeedStable
import HilbertDecidedCut

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

theorem hilbertFieldStable {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K]
    [Field L] [IsAlgClosed L] [Algebra K L]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (x : Fin D.1 → L) (z t : Fin n → L)
    (hz : Joint.relation D.2.2.2 (id : K → K) z x)
    (ht : Query.holds (id : K → K) orbit (Sum.elim z t)) :
    Joint.relation D.2.2.2 (id : K → K) t x :=
  hilbertSeedStable (id : K → K) 1 (fieldDecision decideAtlas α field rep)
    (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
    valid orbit D ok x z t hz ht

end Q473Plus.Effect.Payload
