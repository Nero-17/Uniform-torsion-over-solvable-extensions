import SearchProgramCodec
import SearchProgramBatchRoots
namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (good : α → Prop) (rank : α → ℕ × ℕ)
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (l : List α) (hl : ∀ x ∈ l, good x) (extra : List ℕ)

def batchReplay (x : α) : List ℕ × ℕ :=
  let t := (preparationBatchTicket verify good rank step l hl).val ++ extra
  (t,value x (post (parseCode verify) t []))

theorem batchReplayCheck (x : α) (hx : x ∈ l) :
    programPostCheck x (parseCode verify)
      (Encodable.encode (batchReplay verify good rank step l hl extra x)) = true := by
  apply (programPostCheck_exact _ _ _).mpr
  unfold batchReplay
  apply value_mem
  rw [post_append]
  exact post_preserves (parseCode verify) extra _
    ((preparationBatchTicket verify good rank step l hl).property x hx)

theorem batchReplayDecode (x : α) (hx : x ∈ l) :
    (programPostDecode x (parseCode verify)
      (Encodable.encode (batchReplay verify good rank step l hl extra x))
      (batchReplayCheck verify good rank step l hl extra x hx)).val =
      batchReplay verify good rank step l hl extra x := by
  apply Option.some.inj
  exact (programPostDecode x (parseCode verify) _
    (batchReplayCheck verify good rank step l hl extra x hx)).property.1.symm.trans
      (Encodable.encodek _)

theorem batchReplayBound (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (x : α) (hx : x ∈ l) (k : ℕ) (hk : occ x k) :
    k ≤ (batchReplay verify good rank step l hl extra x).2 := by
  have hit := (programPostCheck_exact _ _ _).mp
    (batchReplayCheck verify good rank step l hl extra x hx)
  exact post_sound (parseCode verify) occ (parse_local verify _ safe)
    _ [] (by simp) (_,_) hit k hk
#print axioms batchReplayBound
end Q473Plus.Effect.FiniteProof
