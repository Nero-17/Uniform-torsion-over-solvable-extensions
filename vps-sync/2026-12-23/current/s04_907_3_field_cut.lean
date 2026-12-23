import Mathlib

open NumberField

namespace Q473.CE74.L907

def cut (a D n : ℕ) (C : ℚ) : ℤ :=
  ⌊-C / (2 * (a : ℚ)) - (D : ℚ) / n⌋ - 1

theorem field_cut
    (threshold_lt : ∀ {a D n d : ℕ} (C : ℚ), 0 < a → 0 < n → 0 < d → d ≤ D →
      (cut a D n C : ℝ) <
        -(C : ℝ) / (2 * (a : ℝ)) - Real.log (d : ℝ) / n)
    {K : Type*} [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen)
    {a D : ℕ} (ha : 0 < a) (C : ℚ) (d : ℤ) (hD : D = d.natAbs)
    (he : let x : 𝓞 K := ⟨p.gen, hp⟩
          let N := Submodule.span ℤ (Set.range (fun i : Fin p.dim => x ^ (i : ℕ)))
          d = (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K)
    (hd : d ≠ 0) :
    let n := Module.finrank ℚ K
    (cut a D n C : ℝ) <
      -(C : ℝ) / (2 * (a : ℝ)) - Real.log ((NumberField.discr K).natAbs : ℝ) / n ∧
    (cut a D n C : ℝ) + Real.log ((NumberField.discr K).natAbs : ℝ) / n <
      -(C : ℝ) / (2 * (a : ℝ)) := by
  intro n
  let x : 𝓞 K := ⟨p.gen, hp⟩
  let N := Submodule.span ℤ (Set.range (fun i : Fin p.dim => x ^ (i : ℕ)))
  let q := (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2
  change d = q * NumberField.discr K at he
  have hdisc : NumberField.discr K ≠ 0 := by
    intro hz
    exact hd (he.trans (by rw [hz, mul_zero]))
  have hbound : (NumberField.discr K).natAbs ≤ D := by
    rw [hD]
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    rw [he, Int.natAbs_mul]
    exact dvd_mul_left _ _
  have hn : 0 < n := Module.finrank_pos
  have h := threshold_lt C ha hn (Int.natAbs_pos.mpr hdisc) hbound
  exact ⟨h, lt_sub_iff_add_lt.mp h⟩

end Q473.CE74.L907
