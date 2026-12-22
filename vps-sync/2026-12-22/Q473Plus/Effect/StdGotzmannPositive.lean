import Q473Plus.Effect.StdGotzmannTheta
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial Q473Plus.Effect.Atlas

theorem GotzmannExpansion.positive {P : Polynomial ℚ} {l : List ℕ}
    (h : GotzmannExpansion P l) (ne : P.eval 1 ≠ 0) : 0 < l.length := by
  cases l with
  | nil => exact (ne (by simp [h.2,binSum])).elim
  | cons => simp

theorem gotzmannX_pos (m : ℕ) (h : ∃ l, GotzmannExpansion (hilbertPolyX m) l) : 0 < gotzmannX m := by
  obtain ⟨l,h⟩ := h
  rw [gotzmannX_spec m l h]
  apply h.positive
  have e := hilbertPolyX_eval m 1
  rw [Nat.cast_one] at e
  rw [e,hilbertX]
  have lev : 0 < level m := (Nat.zero_le _).trans_lt (level_large m)
  positivity

theorem gotzmannG_pos (m : ℕ) (h : ∃ l, GotzmannExpansion (hilbertPolyG m) l) : 0 < gotzmannG m := by
  obtain ⟨l,h⟩ := h
  rw [gotzmannG_spec m l h]
  apply h.positive
  have e := hilbertPolyG_eval m 1
  rw [Nat.cast_one] at e
  rw [e,hilbertG]
  have lev : 0 < level m := (Nat.zero_le _).trans_lt (level_large m)
  positivity

theorem gotzmannD_pos (m : ℕ) (hm : 0 < m) (h : ∃ l, GotzmannExpansion (thetaPoly m) l) :
    0 < gotzmannD m := by
  obtain ⟨l,h⟩ := h
  rw [gotzmannD_spec m l h]
  apply h.positive
  have e := thetaPoly_eval m 1 (by decide)
  rw [Nat.cast_one] at e
  rw [e,hilbertD]
  have lev : 0 < level m := (Nat.zero_le _).trans_lt (level_large m)
  have pos := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left
    (show 2 * level m * 1 - 1 < 2 * level m * 1 by omega) (show 4*m ≠ 0 by omega))
  exact_mod_cast pos.ne'
end Q473Plus.Effect.RankTables.StandardChart

