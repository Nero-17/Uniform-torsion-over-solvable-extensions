import SearchPostEnd
namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]
  (verify : α → Instruction α → ℕ → Bool)
  (good : α → Prop) (rank : α → ℕ × ℕ)

inductive Preparation (bound : ℕ × ℕ) : α → Prop where
  | lower (x : α) (hx : good x) (lt : Prod.Lex (· < ·) (· < ·) (rank x) bound) :
      Preparation bound x
  | node (x : α) (u : Instruction α) (t : ℕ) (yes : verify x u t = true)
      (child : ∀ y ∈ (plans u).flatMap support, Preparation bound y) :
      Preparation bound x

theorem Preparation.emit {bound : ℕ × ℕ} {x : α}
    (p : Preparation verify good rank bound x)
    (ih : ∀ y, good y → Prod.Lex (· < ·) (· < ·) (rank y) bound →
      CanPost (parseCode verify) y) : CanPost (parseCode verify) x := by
  induction p with
  | lower y hy lt => exact ih y hy lt
  | node y u t yes child recs => exact post_emit verify y u t yes recs

theorem preparationHalt
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (x : α) (hx : good x) : CanPost (parseCode verify) x := by
  refine Preparation.emit verify good rank (step x hx) ?_
  intro y hy lt
  exact preparationHalt step y hy
termination_by rank x
decreasing_by exact lt

theorem preparationBound
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (x : α) (hx : good x) (k : ℕ) (hk : occ x k) :
    k ≤ postBound (parseCode verify) x (preparationHalt verify good rank step x hx) := by
  let ticket := postTicket (parseCode verify) x (preparationHalt verify good rank step x hx)
  exact post_sound (parseCode verify) occ (parse_local verify _ safe)
    ticket.val [] (by simp) (_,_) (value_mem x _ ticket.property) k hk
#print axioms preparationHalt
#print axioms preparationBound
end Q473Plus.Effect.FiniteProof
