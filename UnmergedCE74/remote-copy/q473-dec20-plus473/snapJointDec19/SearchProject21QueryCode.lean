import Q473Plus.Effect.OrbitQuery
import Q473Plus.Effect.AtlasEnumeration

namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas

inductive QueryTree where
  | atom (t : ℕ)
  | imp (a b : QueryTree)
  | both (a b : QueryTree)
  | all (n : ℕ) (a : QueryTree)
  | some (n : ℕ) (a : QueryTree)
  deriving Encodable

variable {R I : Type} [Encodable R]

def packQuery : {J : Type} → [Encodable J] → Query R J → QueryTree
  | _, _, .atom t => .atom (Encodable.encode t)
  | _, _, .imp a b => .imp (packQuery a) (packQuery b)
  | _, _, .both a b => .both (packQuery a) (packQuery b)
  | _, _, .all n a => .all n (packQuery a)
  | _, _, .some n a => .some n (packQuery a)

def unpackQuery : {J : Type} → [Encodable J] → QueryTree → Option (Query R J)
  | _, _, .atom t => (Encodable.decode t).map Query.atom
  | _, _, .imp a b => do return .imp (← unpackQuery a) (← unpackQuery b)
  | _, _, .both a b => do return .both (← unpackQuery a) (← unpackQuery b)
  | _, _, .all n a => do return .all n (← unpackQuery a)
  | _, _, .some n a => do return .some n (← unpackQuery a)

theorem unpack_pack_query (q : Query R I) [inst : Encodable I] :
    unpackQuery (packQuery q) = some q := by
  revert inst
  induction q <;> intros <;> simp [packQuery, unpackQuery, *]

instance queryEncodable [Encodable I] : Encodable (Query R I) where
  encode q := Encodable.encode (packQuery q)
  decode n := (Encodable.decode (α := QueryTree) n).bind unpackQuery
  encodek q := by simp [unpack_pack_query]

#print axioms unpack_pack_query
#print axioms queryEncodable
end Q473Plus.Effect.FiniteProof.Project19
