import CommonSourceCut
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 2500000

def payloadCode23 (b : RawRequest) : ℕ :=
  Encodable.encode (requestPayload b)

theorem payloadDecode23 (b : RawRequest) :
    Encodable.decode (α := Input × ℤ) (payloadCode23 b) = some (requestPayload b) :=
  Encodable.encodek _

theorem payloadSolver23 (solver : Input × ℤ →. Cut) (b : RawRequest) (out : Cut) :
    (∃ u, Encodable.decode (α := Input × ℤ) (payloadCode23 b) = some u ∧ out ∈ solver u) ↔
      out ∈ solver (requestPayload b) := by
  rw [payloadDecode23]
  simp

theorem payloadUnique23 (b c : RawRequest) :
    payloadCode23 b = payloadCode23 c ↔ requestPayload b = requestPayload c := by
  constructor
  · intro h
    exact Option.some.inj ((payloadDecode23 b).symm.trans
      ((congrArg (Encodable.decode (α := Input × ℤ)) h).trans (payloadDecode23 c)))
  · exact congrArg Encodable.encode

#print axioms payloadDecode23
#print axioms payloadSolver23
#print axioms payloadUnique23
end Q473Plus.Effect.FiniteProof
