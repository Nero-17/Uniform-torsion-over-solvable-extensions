import Mathlib

namespace Q473.CE74

theorem no_common_matrix_unit_line {K : Type*} [Field K]
    {m : ℕ} (hm : 2 ≤ m) (v : Fin m → K) (hv : v ≠ 0) :
    ¬ (∀ i j : Fin m, ∃ c : K, (fun k : Fin m => if k = i then v j else 0) = c • v) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  obtain ⟨i, hij⟩ : ∃ i : Fin m, i ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by
        have : 1 = j.val := congrArg Fin.val he
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun he => h0 (congrArg Fin.val he.symm)⟩
  obtain ⟨c, hc⟩ := h i j
  have hz : c * v j = 0 := by
    simpa [Ne.symm hij] using (congrFun hc j).symm
  have hc0 := (mul_eq_zero.mp hz).resolve_right hj
  exact hj (by simpa [hc0] using congrFun hc i)

end Q473.CE74
