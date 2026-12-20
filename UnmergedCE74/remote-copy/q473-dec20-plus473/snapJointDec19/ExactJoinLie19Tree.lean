import Q473Plus.Lie.ApproxSound
import Q473Plus.Lie.IntegralTree

namespace Q473Plus.Lie.Greenberg.ApproxTree

variable {A D X : Type} [CommRing A] [DecidableEq A] {p : ℕ} [Fact p.Prime]

theorem binary_depth (ev : A →+* ℤ_[p]) (F : Finset A) {a b : A}
    (n L R m : ℕ) (hm : 0 < m) (u : Expression A)
    (hu : u.value F = ((n + 1 : ℕ) : A) * (a * b))
    (hx : ∀ g ∈ F, (p : ℤ_[p]) ^ ((2 * max L R + (n + 2)) * m) ∣ ev g) :
    (∀ g ∈ insert a F, (p : ℤ_[p]) ^ (L * m) ∣ ev g) ∨
    (∀ g ∈ insert b F, (p : ℤ_[p]) ^ (R * m) ∣ ev g) := by
  have hL := Nat.mul_le_mul_right m (le_max_left L R)
  have hR := Nat.mul_le_mul_right m (le_max_right L R)
  have hn : n + 2 ≤ (n + 2) * m := Nat.le_mul_of_pos_right _ hm
  have hk : n + 2 + (L * m + R * m) ≤ (2 * max L R + (n + 2)) * m := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have h := remove_constant ev F n _ (L * m + R * m) u hu hk hx
  rw [map_mul] at h
  rcases split_mul PadicInt.prime_p (L * m) (R * m) h with ha | hb
  · left
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ha
    · exact dvd_trans (pow_dvd_pow _ (by omega : L * m ≤ (2 * max L R + (n + 2)) * m)) (hx g hg)
  · right
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hb
    · exact dvd_trans (pow_dvd_pow _ (by omega : R * m ≤ (2 * max L R + (n + 2)) * m)) (hx g hg)

theorem checked_lifting (test : Finset A → A → D → Bool) (ev : X → A →+* ℤ_[p])
    (near : ℕ → X → X → Prop)
    (weak : ∀ {n m x y}, n ≤ m → near m x y → near n x y)
    (chartLift : ∀ F q d, test F q d = true → ∀ s : ℕ, 0 < s → ∀ x,
      (∀ a ∈ F, (p : ℤ_[p])^(12*s) ∣ ev x a) → ¬ (p : ℤ_[p])^s ∣ ev x q →
      ∃ y, near s x y ∧ ∀ a ∈ F, ev y a = 0)
    (T : ApproxTree A D) (F : Finset A) (ok : check test 1 F T = true)
    (m : ℕ) (hm : 0 < m) (x : X)
    (hx : ∀ a ∈ F, (p : ℤ_[p])^(threshold T*m) ∣ ev x a) :
    ∃ y, near m x y ∧ ∀ a ∈ F, ev y a = 0 := by
  induction T generalizing F with
  | vanish n u =>
    simp only [check,decide_eq_true_eq] at ok
    rw [threshold] at hx
    have h := remove_constant (ev x) F n _ 1 u ok
      (Nat.le_mul_of_pos_right (n+3) hm) hx
    rw [pow_one,map_one] at h
    exact (PadicInt.prime_p.not_unit (isUnit_of_dvd_one h)).elim
  | branch a b n u l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [threshold] at hx
    rcases binary_depth (ev x) F n (threshold l) (threshold r) m hm u ok.1.1 hx with h | h
    · obtain ⟨y,hy,hz⟩ := il _ ok.1.2 h
      exact ⟨y,hy,fun g hg => hz g (Finset.mem_insert_of_mem hg)⟩
    · obtain ⟨y,hy,hz⟩ := ir _ ok.2 h
      exact ⟨y,hy,fun g hg => hz g (Finset.mem_insert_of_mem hg)⟩
  | chart q d l ih =>
    simp only [check,Bool.and_eq_true] at ok
    rw [threshold,mul_assoc] at hx
    by_cases h : (p : ℤ_[p])^(threshold l*m) ∣ ev x q
    · obtain ⟨y,hy,hz⟩ := ih _ ok.2 (by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact h
        · exact (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 12))).trans (hx g hg))
      exact ⟨y,hy,fun g hg => hz g (Finset.mem_insert_of_mem hg)⟩
    · obtain ⟨y,hy,hz⟩ := chartLift _ _ _ ok.1 _ (Nat.mul_pos (positive l) hm) x hx h
      exact ⟨y,weak (Nat.le_mul_of_pos_left m (positive l)) hy,hz⟩

end Q473Plus.Lie.Greenberg.ApproxTree
