import SearchProgramHalt
import CommonPrepare

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]
  (verify : α → Instruction α → ℕ → Bool)
  (good : α → Prop) (rank : α → ℕ × ℕ)

def preparationBatchTicket
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (l : List α) (hl : ∀ x ∈ l, good x) :
    {t : List ℕ // ∀ x ∈ l, x ∈ (post (parseCode verify) t []).map Prod.fst} :=
  postBatchTicket (parseCode verify) l
    (fun x hx => preparationHalt verify good rank step x (hl x hx)) []

theorem preparationBatchBound
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (l : List α) (hl : ∀ x ∈ l, good x) (x : α) (hx : x ∈ l) (k : ℕ) (hk : occ x k) :
    k ≤ value x (post (parseCode verify)
      (preparationBatchTicket verify good rank step l hl).val []) := by
  let ticket := preparationBatchTicket verify good rank step l hl
  exact post_sound (parseCode verify) occ (parse_local verify _ safe)
    ticket.val [] (by simp) (_,_) (value_mem x _ (ticket.property x hx)) k hk

#print axioms preparationBatchBound
end Q473Plus.Effect.FiniteProof
