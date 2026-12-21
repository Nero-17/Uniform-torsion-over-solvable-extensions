import InnerPathPostAppend75
import InnerPathParseAppend75

namespace Q473Plus.Effect.FiniteProof
open Machine Extend19 Degree SearchProgramRoot Payload Leaf19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    (entry : ℕ → Option (wideNode J D))
    (check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool)
    (lift : wideNode J D → ℕ → Option (ℕ × wideNode J D))
    (rows extra : List (wideNode J D × wideNode J D × List (wideNode J D)))

local notation "old75" => parseCode (registryVerify75 J D entry check lift rows)
local notation "new75" => parseCode (registryVerify75 J D entry check lift (rows ++ extra))

theorem registryTicketAppend75 (x : ℕ ⊕ wideNode J D) (h : CanPost old75 x) :
    let ticket := (postTicket old75 x h).val
    let replay := ticket.filter (fun j => (old75 j).isSome)
    (x,postBound old75 x h) ∈ post new75 replay [] ∧
      value x (post new75 replay []) = postBound old75 x h ∧
      x ∈ (post new75 ticket []).map Prod.fst := by
  intro ticket replay
  have transfer := registryParseAppend75 J D entry check lift rows extra
  have same : post new75 replay [] = post old75 ticket [] :=
    exactPostAppend75 transfer ticket []
  have hit : x ∈ (post old75 ticket []).map Prod.fst := (postTicket old75 x h).property
  rw [same]
  exact ⟨value_mem x _ hit,rfl,postAppend75 transfer ticket [] [] (fun _ h => h) hit⟩

theorem registryDerivesAppend75 (x : ℕ ⊕ wideNode J D) (d : ℕ)
    (derivation : Derives (readPlans old75) (x,d)) :
    Derives (readPlans new75) (x,d) :=
  derivesAppend75 (registryParseAppend75 J D entry check lift rows extra) (x,d) derivation

#print axioms registryTicketAppend75
#print axioms registryDerivesAppend75
end Q473Plus.Effect.FiniteProof
