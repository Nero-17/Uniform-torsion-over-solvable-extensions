import Mathlib

open Filter
namespace Q473.CE74.PhaseDepth

theorem minimum_depth {I : Type*} [Fintype I] [Nonempty I]
    (a : I → ℚ) (ha : ∀ i, 0 < a i) (p : ℕ) (hp : 0 < p)
    (b : I → Fin p → ℚ) (d : I → ℕ → ℚ)
    (hd : ∀ i h, d i h = a i * 2 ^ h + b i ⟨h % p, Nat.mod_lt h hp⟩) :
    ∃ m : ℚ, 0 < m ∧ IsLeast (Set.range a) m ∧
      ∃ r : Fin p → ℚ,
        (∀ᶠ h : ℕ in atTop, IsLeast (Set.range fun i => d i h)
          (m * 2 ^ h + r ⟨h % p, Nat.mod_lt h hp⟩)) ∧
        ∀ i t, (∃ c : ℚ, ∀ᶠ h : ℕ in atTop, h % p = (t : Fin p).val →
          d i h - (m * 2 ^ h + r t) = c) ∨
          (∀ C : ℚ, ∀ᶠ h : ℕ in atTop, h % p = t.val →
            C ≤ d i h - (m * 2 ^ h + r t)) := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have lo : ∀ i, a j ≤ a i := fun i => hj i (Finset.mem_univ i)
  let S := Finset.univ.filter fun i => a i = a j
  have hs : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have sel : ∀ t : Fin p, ∃ k ∈ S, ∀ i ∈ S, b k t ≤ b i t :=
    fun t => Finset.exists_min_image S (fun i => b i t) hs
  choose k hk hmin using sel
  let r := fun t => b (k t) t
  have grow (i : I) (hi : a j < a i) (t : Fin p) (C : ℚ) :
      ∀ᶠ h : ℕ in atTop, C ≤ a i * 2 ^ h + b i t - (a j * 2 ^ h + r t) := by
    have ht : Tendsto (fun h : ℕ => (2 : ℚ) ^ h) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [ht.eventually (eventually_ge_atTop
      ((C + r t - b i t) / (a i - a j)))] with h hh
    have u := (div_le_iff₀ (sub_pos.mpr hi)).mp hh
    change C + r t - b i t ≤ (2 : ℚ) ^ h * (a i - a j) at u
    linarith
  refine ⟨a j, ha j, ⟨⟨j, rfl⟩, ?_⟩, r, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact lo i
  · have lower : ∀ᶠ h : ℕ in atTop, ∀ i t, a j * 2 ^ h + r t ≤ a i * 2 ^ h + b i t := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro t
      rcases (lo i).eq_or_lt with he | hl
      · exact Eventually.of_forall fun h => by
          have hb : r t ≤ b i t := hmin t i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)
          rw [he]
          linarith
      · filter_upwards [grow i hl t 0] with h hh
        exact sub_nonneg.mp hh
    filter_upwards [lower] with h hh
    let t : Fin p := ⟨h % p, Nat.mod_lt h hp⟩
    constructor
    · refine ⟨k t, ?_⟩
      change d (k t) h = a j * 2 ^ h + b (k t) t
      rw [hd, (Finset.mem_filter.mp (hk t)).2]
    · rintro _ ⟨i, rfl⟩
      change a j * 2 ^ h + r t ≤ d i h
      rw [hd]
      exact hh i t
  · intro i t
    rcases (lo i).eq_or_lt with he | hl
    · left
      refine ⟨b i t - r t, Eventually.of_forall fun h ht => ?_⟩
      rw [hd, (show (⟨h % p, Nat.mod_lt h hp⟩ : Fin p) = t from Fin.ext ht), he]
      ring
    · right
      intro C
      filter_upwards [grow i hl t C] with h hh
      intro ht
      rw [hd, (show (⟨h % p, Nat.mod_lt h hp⟩ : Fin p) = t from Fin.ext ht)]
      exact hh

end Q473.CE74.PhaseDepth
