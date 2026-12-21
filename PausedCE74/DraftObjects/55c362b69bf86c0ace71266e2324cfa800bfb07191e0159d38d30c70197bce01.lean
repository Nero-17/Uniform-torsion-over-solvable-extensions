import Mathlib
namespace Q473Plus.Cad

theorem volume_regular_loop_return {G S : Type*} [Group G]
    (act : G →* Equiv.Perm S) (base : S)
    (regular : Function.Bijective (fun g : G => act g base)) (γ : G) :
    ∀ s : S, ∀ n : ℕ, (act γ ^ n) s = s ↔ orderOf γ ∣ n := by
  intro s n
  obtain ⟨g,rfl⟩ := regular.2 s
  change (act γ ^ n) (act g base) = act g base ↔ _
  rw [← map_pow, ← Equiv.Perm.mul_apply, ← map_mul, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have eq : γ ^ n * g = g := regular.1 h
    exact mul_right_cancel (eq.trans (one_mul g).symm)
  · intro h
    rw [h, one_mul]

theorem volume_regular_fixed_layer {G H S : Type*} [Group G] [Group H]
    (red : G →* H) (act : H →* Equiv.Perm S) (base : S)
    (regular : Function.Bijective (fun h : H => act h base))
    (γ : G) (finiteOrder : 0 < orderOf γ)
    (torsionFree : ∀ x : G, red x = 1 → (∃ n : ℕ, 0 < n ∧ x ^ n = 1) → x = 1) :
    ∀ s : S, ∀ n : ℕ, (act (red γ) ^ n) s = s ↔ orderOf γ ∣ n := by
  intro s n
  rw [volume_regular_loop_return act base regular (red γ) s n,
    orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, ← map_pow]
  constructor
  · intro h
    apply torsionFree _ h
    refine ⟨orderOf γ, finiteOrder, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  · intro h
    rw [h, map_one]

open scoped Classical in
theorem volume_regular_fixed_sheets {G S : Type*} [Group G] [Fintype S]
    (act : G →* Equiv.Perm S) (base : S)
    (regular : Function.Bijective (fun g : G => act g base)) (γ : G) :
    (Finset.univ.filter (fun s : S => (act γ ^ (0 : ℕ)) s = s)) = Finset.univ ∧
    ∀ n : ℕ, 0 < n →
      (γ ^ n = 1 → (Finset.univ.filter (fun s : S => (act γ ^ n) s = s)) = Finset.univ) ∧
      (γ ^ n ≠ 1 → (Finset.univ.filter (fun s : S => (act γ ^ n) s = s)) = ∅) := by
  constructor
  · simp
  intro n _
  have h (s : S) : (act γ ^ n) s = s ↔ γ ^ n = 1 :=
    (volume_regular_loop_return act base regular γ s n).trans orderOf_dvd_iff_pow_eq_one
  constructor
  · intro he
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, h s, he, and_self]
  · intro hn
    ext s
    simp [h s, hn]

end Q473Plus.Cad
