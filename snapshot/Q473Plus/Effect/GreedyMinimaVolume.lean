import Q473Plus.Effect.MetricBranch

namespace Q473Plus.Effect.RankTables
open Module
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def MinkowskiSecondCube (r : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  ∀ j : (Fin r → ℤ) →+ V, Function.Injective j → (∀ C : ℝ, {x | ‖j x‖ ≤ C}.Finite) →
  ∀ radii : Fin r → ℝ, (∀ i, 0 < radii i) →
    (∀ i, finrank ℝ (Submodule.span ℝ (j '' {x | ‖j x‖ < radii i})) ≤ i.val) →
    (∏ i, radii i) ≤ (Real.sqrt r)^r * Real.sqrt |(Matrix.gram ℝ
      (fun i : Fin r => j (Pi.single i 1))).det|

theorem greedy_volume [FiniteDimensional ℝ V] (mink : MinkowskiSecondCube r V)
    (j : (Fin r → ℤ) →+ V) (inj : Function.Injective j)
    (finite : ∀ C : ℝ, {x | ‖j x‖ ≤ C}.Finite)
    (v : Fin r → (Fin r → ℤ))
    (h : ∀ i, j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) ∧
      ∀ x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) → ‖j (v i)‖ ≤ ‖j x‖) :
    let vol := Real.sqrt |(Matrix.gram ℝ (fun i : Fin r => j (Pi.single i 1))).det|
    0 < vol ∧ (∏ i, ‖j (v i)‖) ≤ (r : ℝ)^r * vol := by
  intro vol
  have hp (i : Fin r) : 0 < ‖j (v i)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact (h i).1 (hz.symm ▸ Submodule.zero_mem _)
  have hs := mink j inj finite (fun i => ‖j (v i)‖) hp (by
    intro i
    apply le_trans (Submodule.finrank_mono (Submodule.span_le.mpr
      (show j '' {x | ‖j x‖ < ‖j (v i)‖} ⊆ Submodule.span ℝ (j '' (v '' Set.Iio i)) from by
        rintro _ ⟨x,hx,rfl⟩
        by_contra hn
        exact (not_lt.mpr ((h i).2 x hn)) hx)))
    apply le_trans (finrank_span_le_ncard _ ((Set.finite_Iio i).image v |>.image j))
    apply le_trans (Set.ncard_image_le (hs := (Set.finite_Iio i).image v))
    apply le_trans (Set.ncard_image_le (hs := Set.finite_Iio i))
    rw [show Set.Iio i = (Finset.Iio i : Set (Fin r)) by ext; simp, Set.ncard_coe_finset, Fin.card_Iio])
  have cmp : Real.sqrt r ≤ (r : ℝ) := by
    cases r with
    | zero => simp
    | succ n => exact Real.sqrt_le_left (by positivity) |>.mpr (le_self_pow₀ (by norm_cast; omega) (by decide))
  have hv : 0 ≤ vol := Real.sqrt_nonneg _
  refine ⟨?_,hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cmp _) hv)⟩
  by_contra! hzero
  have hz : vol = 0 := le_antisymm hzero hv
  change _ ≤ _ * vol at hs
  rw [hz,mul_zero] at hs
  exact (not_lt.mpr hs) (Finset.prod_pos fun i _ => hp i)

end Q473Plus.Effect.RankTables
