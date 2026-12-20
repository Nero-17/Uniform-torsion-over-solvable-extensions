import Mathlib.Computability.Partrec

namespace SearchEffective23Min

def prefixHit (hit : ℕ → ℕ → Bool) (x k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun v prev => cond (hit x v) true prev) k

open Computable in
theorem prefixHit_computable {hit : ℕ → ℕ → Bool} (h : Computable₂ hit) :
    Computable₂ (prefixHit hit) := by
  refine Computable.nat_rec (f := fun a : ℕ × ℕ => a.2) (g := fun _ => false)
    (h := fun a p => cond (hit a.1 p.1) true p.2) snd (const false) ?_
  unfold Computable₂
  exact Computable.cond (h.comp (fst.comp fst) (fst.comp snd)) (const true) (snd.comp snd)

theorem prefixHit_spec (hit : ℕ → ℕ → Bool) (x k : ℕ) :
    prefixHit hit x k = true ↔ ∃ v < k, hit x v = true := by
  induction k with
  | zero => simp [prefixHit]
  | succ k ih =>
    change cond (hit x k) true (prefixHit hit x k) = true ↔ _
    cases e : hit x k with
    | true => exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, e⟩, fun _ => rfl⟩
    | false =>
      change prefixHit hit x k = true ↔ _
      rw [ih]
      constructor
      · rintro ⟨v, hv, hv'⟩
        exact ⟨v, Nat.lt_succ_of_lt hv, hv'⟩
      · rintro ⟨v, hv, hv'⟩
        rcases (Nat.le_of_lt_succ hv).eq_or_lt with rfl | hv
        · simp [e] at hv'
        · exact ⟨v, hv, hv'⟩

end SearchEffective23Min
