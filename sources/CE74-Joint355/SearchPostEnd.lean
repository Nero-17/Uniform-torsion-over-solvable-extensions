import SearchPostSound
import SearchRealized

namespace Q473Plus.Effect.FiniteProof
open Machine Payload.GeometricFamily
variable {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)

theorem post_emit (x : α) (u : Instruction α) (t : ℕ) (ok : verify x u t = true)
    (children : ∀ y ∈ (plans u).flatMap support, CanPost (parseCode verify) y) :
    CanPost (parseCode verify) x := by
  apply post_join _ x (Encodable.encode (x,u,t)) (plans u) _ children
  unfold parseCode
  rw [Encodable.encodek]
  simp [ok]

variable {K : Type} [Field K] (family : α → Ranked K)

def Progress (x : α) : Prop :=
  ∃ u t, verify x u t = true ∧
    ∀ y ∈ (plans u).flatMap support, (family y).family.FibreAt ℂ ∧
      Prod.Lex (· < ·) (· < ·) (family y).rank (family x).rank

theorem all_halt
    (step : ∀ x, (family x).family.FibreAt ℂ → Progress verify family x)
    (x : α) (hx : (family x).family.FibreAt ℂ) : CanPost (parseCode verify) x := by
  obtain ⟨u,t,ok,smaller⟩ := step x hx
  apply post_emit verify x u t ok
  intro y hy
  obtain ⟨good,lt⟩ := smaller y hy
  exact all_halt step y good
termination_by (family x).rank
decreasing_by exact lt

def postOccurs (x : α) := (family x).family.occurs

theorem post_result
    (safe : ∀ x u t, verify x u t = true → ∀ k, postOccurs family x k →
      sampleCheck (postOccurs family) k u)
    (x : α) (h : CanPost (parseCode verify) x) :
    Degree.familyBound (family x).family (postBound (parseCode verify) x h) := by
  classical
  let ticket := postTicket (parseCode verify) x h
  have ok := post_sound (parseCode verify) (postOccurs family)
    (parse_local verify _ safe) ticket.val [] (by simp)
    (x,postBound (parseCode verify) x h) (value_mem x _ ticket.property)
  intro b hb
  have bd (s : Finset ((family x).family.points b)) :
      s.card ≤ postBound (parseCode verify) x h :=
    ok _ ((family x).family.sample hb s Subtype.val Subtype.val_injective)
  have fin : Finite ((family x).family.points b) := by
    by_contra hf
    let : Infinite ((family x).family.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq ((family x).family.points b)
      (postBound (parseCode verify) x h + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite ((family x).family.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩

theorem all_result
    (safe : ∀ x u t, verify x u t = true → ∀ k, postOccurs family x k →
      sampleCheck (postOccurs family) k u)
    (step : ∀ x, (family x).family.FibreAt ℂ → Progress verify family x)
    (x : α) (hx : (family x).family.FibreAt ℂ) :
    Degree.familyBound (family x).family
      (postBound (parseCode verify) x (all_halt verify family step x hx)) :=
  post_result verify family safe x _

#print axioms all_halt
#print axioms all_result
end Q473Plus.Effect.FiniteProof
