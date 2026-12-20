import SearchPost

namespace Q473Plus.Effect.FiniteProof
open Machine

variable {α : Type} [DecidableEq α] [Encodable α] (parse : ℕ → Option (α × List (Strata α)))

theorem post_sound (occ : α → ℕ → Prop)
    (localCheck : ∀ j a ps, parse j = some (a,ps) → ∀ k, occ a k →
      ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occ c m) p k)
    (t : List ℕ) (s : List (α × ℕ))
    (hs : ∀ q ∈ s, ∀ m, occ q.1 m → m ≤ q.2) :
    ∀ q ∈ post parse t s, ∀ m, occ q.1 m → m ≤ q.2 := by
  induction t generalizing s with
  | nil => exact hs
  | cons j t ih =>
    rw [post]
    apply ih
    unfold postStep
    cases h : parse j with
    | none => exact hs
    | some pair =>
      obtain ⟨a,ps⟩ := pair
      change ∀ q ∈ (if ∀ y ∈ ps.flatMap support, y ∈ s.map Prod.fst then
        (a,maximum (fun y => value y s) ps) :: s else s), ∀ m, occ q.1 m → m ≤ q.2
      split
      · rename_i ready
        intro q hq m hm
        rcases List.mem_cons.mp hq with rfl | old
        · obtain ⟨p,hp,rep⟩ := localCheck j a ps h m hm
          apply le_trans _ (le_maximum (fun y => value y s) ps p hp)
          apply rep.le_on_support
          intro c hc n hn
          rcases hn with rfl | hn
          · exact Nat.zero_le _
          · exact hs (c,value c s) (value_mem c s
              (ready c (List.mem_flatMap.mpr ⟨p,hp,hc⟩))) n hn
        · exact hs q old m hm
      · exact hs

#print axioms post_sound
end Q473Plus.Effect.FiniteProof
