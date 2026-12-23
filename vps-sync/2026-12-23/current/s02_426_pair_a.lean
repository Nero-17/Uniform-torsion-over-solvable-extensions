import Mathlib

open Filter

namespace Q473.CE74.Minor426A

-- F can be atTop restricted to any infinite phase, for any fixed order k.
theorem phase_minimum {ι : Type*} [Finite ι]
    (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop)
    (v : ι → ℕ → ℝ) (a b : ι → ℝ) (m base : ℕ → ℝ) (s c C : ℝ)
    (aff : ∀ i, ∀ᶠ h in F, v i h = a i * (2 : ℝ)^h + b i)
    (ref : ∀ᶠ h in F, base h = s * (2 : ℝ)^h + c)
    (least : ∀ᶠ h in F, IsLeast (Set.range fun i => v i h) (m h))
    (bound : ∀ᶠ h in F, |m h - base h| ≤ C) :
    ∃ i, a i = s ∧ ∀ᶠ h in F,
      m h = v i h ∧ m h = s * (2 : ℝ)^h + b i ∧ m h - base h = b i - c := by
  have grow : Tendsto (fun h : ℕ => (2 : ℝ)^h) F atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).mono_left hF
  have allAff : ∀ᶠ h in F, ∀ i, v i h = a i * (2 : ℝ)^h + b i :=
    eventually_all.mpr aff
  have slopes : ∀ᶠ h in F, ∀ i, v i h = m h → a i = s := by
    apply eventually_all.mpr
    intro i
    rcases lt_trichotomy (a i) s with hlt | heq | hgt
    · have big := grow.eventually (eventually_gt_atTop ((C + b i - c) / (s - a i)))
      filter_upwards [big, aff i, ref, bound] with h hh hv hr hb
      intro hi
      have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hh
      nlinarith [(abs_le.mp hb).1]
    · exact Eventually.of_forall fun _ _ => heq
    · have big := grow.eventually (eventually_gt_atTop ((C + c - b i) / (a i - s)))
      filter_upwards [big, aff i, ref, bound] with h hh hv hr hb
      intro hi
      have hmul := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hh
      nlinarith [(abs_le.mp hb).2]
  obtain ⟨h₀, hl₀, ha₀, hs₀⟩ := (least.and (allAff.and slopes)).exists
  obtain ⟨i, hi⟩ := hl₀.1
  have hsi := hs₀ i hi
  refine ⟨i, hsi, ?_⟩
  filter_upwards [least, allAff, slopes, ref] with h hl ha hs hr
  obtain ⟨j, hj⟩ := hl.1
  have hsj := hs j hj
  have h₁ : v i h₀ ≤ v j h₀ := hi.le.trans (hl₀.2 ⟨j, rfl⟩)
  have h₂ : m h ≤ v i h := hl.2 ⟨i, rfl⟩
  rw [ha₀ i, ha₀ j, hsi, hsj] at h₁
  have hb : b i ≤ b j := by linarith
  have hm : m h = v i h := by
    apply le_antisymm h₂
    calc
      v i h ≤ v j h := by
        rw [ha i, ha j, hsi, hsj]
        linarith
      _ = m h := hj
  refine ⟨hm, ?_, ?_⟩
  · rw [hm, ha i, hsi]
  · rw [hm, ha i, hsi, hr]
    ring

end Q473.CE74.Minor426A
