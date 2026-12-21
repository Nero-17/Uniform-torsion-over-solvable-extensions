import CoprimeLayer90

namespace Q473Plus.Lie.Grid.Model

theorem split_three91 (k : ℕ) (hk : 0 < k) :
    ∃ a m : ℕ, k = 3^a*m ∧ ¬ 3 ∣ m := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hd : 3 ∣ k
    · obtain ⟨q, hq⟩ := hd
      obtain ⟨a, m, he, hm⟩ := ih q (by omega) (by omega)
      refine ⟨a+1, m, ?_, hm⟩
      rw [hq, he, pow_succ', mul_assoc]
    · exact ⟨0, k, by simp, hd⟩

variable {R S G : Type*} [Ring R] [Ring S] [CharP S 3] [Group G]

theorem positive_power_ne_one91 (ρ : R →+* S)
    (cancel : ∀ z : R, (3:R) * z = 0 → z = 0)
    (A X : R) (n : ℕ) (hn : 1 ≤ n) (h : A = 1 + (3:R)^n * X)
    (hx : ρ X ≠ 0) (k : ℕ) (hk : 0 < k) : A ^ k ≠ 1 := by
  obtain ⟨a, m, he, hm⟩ := split_three91 k hk
  rw [he]
  exact cube_coprime_nontrivial90 ρ cancel A X n hn h hx a m hm

theorem finite_order_layer91 (ρ : R →+* S)
    (cancel : ∀ z : R, (3:R) * z = 0 → z = 0)
    (τ : G →* Rˣ) (g : G) (hg : IsOfFinOrder g)
    (X : R) (n : ℕ) (hn : 1 ≤ n)
    (h : (τ g).val = 1 + (3:R)^n * X) : ρ X = 0 := by
  by_contra hx
  apply positive_power_ne_one91 ρ cancel _ X n hn h hx (orderOf g)
    (orderOf_pos_iff.mpr hg)
  have he : (τ g) ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  simpa using congrArg Units.val he

end Q473Plus.Lie.Grid.Model
