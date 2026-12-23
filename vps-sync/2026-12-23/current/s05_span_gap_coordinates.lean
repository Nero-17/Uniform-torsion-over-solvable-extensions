import s05_span_conditional
import s05_span_rank_cast
import s05_span_mem_descent

namespace Q473.CE74.Span1349

open Module Submodule Q473.SpanDescent Q473.S05.SpanRankCast

variable {n V : Type*} [Finite n] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem span_gap_coordinates (e : (n → ℝ) ≃ₗ[ℝ] V) (L : Set (n → ℚ))
    {u : n → ℚ} (hu : u ∈ L) {m P a b : ℝ} {i : ℕ}
    (hlen : ‖e (j u)‖ = Real.sqrt (2 * m)) (hP : 1 ≤ P)
    (ha : Minimum ((fun x => e (j x)) '' L) i a)
    (hb : Minimum ((fun x => e (j x)) '' L) (i + 1) b)
    (gap : P ^ 2 * max a (Real.sqrt (2 * m)) < b) :
    let A := {x : n → ℚ | x ∈ L ∧ ‖e (j x)‖ ≤ a}
    finrank ℚ (span ℚ A) = i ∧ u ∈ span ℚ A := by
  intro A
  let T : (n → ℚ) → V := fun x => e (j x)
  have hm : 0 ≤ max a (Real.sqrt (2 * m)) :=
    le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have hmax : max a (Real.sqrt (2 * m)) < b :=
    lt_of_le_of_lt (le_mul_of_one_le_left hm (one_le_pow₀ hP)) gap
  have hab : a < b := lt_of_le_of_lt (le_max_left _ _) hmax
  have hub : ‖T u‖ < b := hlen.trans_lt (lt_of_le_of_lt (le_max_right _ _) hmax)
  obtain ⟨lo, mem⟩ := span_gap ha hb hab
  have hi : finrank ℝ (short (T '' L) a) ≤ i := by
    by_contra! h
    exact (not_le_of_gt hab) (hb.2 (show i + 1 ≤ finrank ℝ (short (T '' L) a)
      from Nat.succ_le_of_lt h))
  have rank : finrank ℝ (short (T '' L) a) = i := le_antisymm hi lo
  have image : e.toLinearMap '' (j '' A) = {y : V | y ∈ T '' L ∧ ‖y‖ ≤ a} := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨j x, ⟨x, ⟨hx, h⟩, rfl⟩, rfl⟩
  have transport : (span ℝ (j '' A)).map e.toLinearMap = short (T '' L) a := by
    rw [Submodule.map_span, image]
    rfl
  have hmem : T u ∈ short (T '' L) a := mem _ ⟨u, hu, rfl⟩ hub
  rw [← transport, e.finrank_map_eq] at rank
  rw [← transport] at hmem
  obtain ⟨y, hy, he⟩ := hmem
  have ey : y = j u := e.injective he
  exact ⟨(finrank_span_cast A).symm.trans rank, span_mem_descent A u (ey ▸ hy)⟩

end Q473.CE74.Span1349
