import Q473Plus.Lie.ApproxSound

namespace Q473Plus.Lie.Greenberg.ApproxTree
variable {A D : Type} [CommRing A] [DecidableEq A]
    {p : ℕ} [Fact p.Prime]

def exactBound : ApproxTree A D → ℕ
  | .vanish _ _ => 1
  | .branch _ _ _ _ l r => max (exactBound l) (exactBound r)
  | .chart q d l => threshold (.chart q d l)

theorem exactFixedEntry (test : Finset A → A → D → Bool) (f : A)
    (ev : A →+* ℤ_[p]) (goal : ℕ → Prop)
    (op : ∀ G q d, test G q d = true → ∀ s : ℕ, 0 < s →
      (∀ a ∈ G, (p : ℤ_[p])^(12*s) ∣ ev a) →
      (¬ (p : ℤ_[p])^s ∣ ev q) → goal s)
    (T : ApproxTree A D) (F : Finset A) (cert : check test f F T = true)
    (t : ℕ) (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev f)
    (hx : ∀ a ∈ F, ev a = 0) :
    ∃ s, 1 ≤ s ∧ s ≤ exactBound T * (t+1) ∧ goal s := by
  induction T generalizing F with
  | vanish n u =>
    simp only [check,decide_eq_true_eq] at cert
    exact (hf (remove_constant ev F n (n+2+(t+1)) (t+1) u cert le_rfl
      (fun a ha => by rw [hx a ha]; exact dvd_zero _))).elim
  | chart q d l _ =>
    rw [exactBound]
    exact verified test f ev goal op _ F cert t hf
      (fun a ha => by rw [hx a ha]; exact dvd_zero _)
  | branch a b n u l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
    have h := Expression.deep F ev 0 1
      (fun a ha => by rw [hx a ha]; exact dvd_zero _) u
    rw [pow_one,zero_dvd_iff,cert.1.1,map_mul,map_natCast,map_mul] at h
    have hn : ((n+1 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [exactBound]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn) with ha | hb
    · obtain ⟨s,hs,hu,hg⟩ := il (insert a F) cert.1.2 (by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ha
        · exact hx g hg)
      exact ⟨s,hs,hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),hg⟩
    · obtain ⟨s,hs,hu,hg⟩ := ir (insert b F) cert.2 (by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact hb
        · exact hx g hg)
      exact ⟨s,hs,hu.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),hg⟩

end Q473Plus.Lie.Greenberg.ApproxTree
