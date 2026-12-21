import InnerPathRegistry68

namespace Q473Plus.Effect.FiniteProof
open Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem innerPathRegister68 [DecidableEq (wideNode J D)]
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (valid : ∀ a b fs, (a,b,fs) ∈ rows → ProjectionRow68 J F cs f N a b fs)
    (a b : wideNode J D) (fs : List (wideNode J D))
    (checked : ProjectionRow68 J F cs f N a b fs) :
    let next := rows ++ [(a,b,fs)]
    projectionLookup68 next a rows.length = some (b,fs) ∧
    (∀ c t, t < rows.length → projectionLookup68 next c t = projectionLookup68 rows c t) ∧
    (∀ c d gs, (c,d,gs) ∈ next → ProjectionRow68 J F cs f N c d gs) ∧
    (∀ c t d gs, projectionLookup68 next c t = some (d,gs) →
      ProjectionRow68 J F cs f N c d gs) := by
  intro next
  have all : ∀ c d gs, (c,d,gs) ∈ next → ProjectionRow68 J F cs f N c d gs := by
    intro c d gs hm
    rcases List.mem_append.mp hm with old | new
    · exact valid c d gs old
    · have he : (c,d,gs) = (a,b,fs) := List.mem_singleton.mp new
      cases he
      exact checked
  refine ⟨?_,fun c t ht => projectionLookup68_append rows [(a,b,fs)] c t ht,all,?_⟩
  · apply (projectionLookup68_iff next a rows.length b fs).mpr
    unfold next
    rw [List.getElem?_append_right (le_refl rows.length),Nat.sub_self]
    rfl
  · exact projectionTables68 J F cs f N next all

#print axioms innerPathRegister68
end Q473Plus.Effect.FiniteProof
