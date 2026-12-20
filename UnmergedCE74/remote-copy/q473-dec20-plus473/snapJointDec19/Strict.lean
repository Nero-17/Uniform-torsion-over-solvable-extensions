import SearchThresholdBound

namespace Q473Plus.Effect

def strictRationalCut (C : ℚ) (a D : ℕ) : ℤ :=
  ⌊-C / (2 * (a : ℚ)) - D⌋ - 1

theorem strictRationalCut_lt (K : Type) [Field K] [NumberField K]
    (C : ℚ) (a D r : ℕ) (hr : 0 < r) (disc : (NumberField.discr K).natAbs ≤ D) :
    (strictRationalCut C a D : ℝ) <
      -(C : ℝ) / (2 * a) - Real.log (NumberField.discr K).natAbs / r := by
  have hd := lt_of_lt_of_le (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) disc
  have hlog : Real.log D / r ≤ (D : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).mpr
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hd : (0 : ℝ) < D)).trans
      ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right (by positivity) h₁))
  refine lt_of_lt_of_le ?_ (sub_le_sub_left ((logDiscBound K r D disc).trans hlog) _)
  have h : (strictRationalCut C a D : ℚ) < -C / (2 * (a : ℚ)) - D := by
    unfold strictRationalCut
    rw [Int.cast_sub, Int.cast_one]
    exact lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (Int.floor_le _)
  exact_mod_cast h

theorem strictRationalCut_closed (K : Type) [Field K] [NumberField K]
    (C : ℚ) (a D r : ℕ) (hr : 0 < r) (disc : (NumberField.discr K).natAbs ≤ D)
    {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (height : X → ℝ)
    (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (lower : ∀ x ∉ aux, rational x → -(C : ℝ) / a ≤ height x)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (upper : ∀ x ∉ E, rational x → height x ≤ height x / 2 +
      Real.log (NumberField.discr K).natAbs / r + strictRationalCut C a D) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  refine ⟨ca.union ce, ?_, ?_⟩
  · rw [Set.compl_union]
    rw [← Set.univ_inter (auxᶜ ∩ Eᶜ)]
    apply PreirreducibleSpace.isPreirreducible_univ
    · exact ca.isOpen_compl
    · exact ce.isOpen_compl
    · simpa only [Set.univ_inter] using na
    · simpa only [Set.univ_inter] using ne
  · intro x hx
    by_contra h
    have lo := lower x (fun h' => h (Or.inl h')) hx
    have hi := upper x (fun h' => h (Or.inr h')) hx
    have cut := strictRationalCut_lt K C a D r hr disc
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div] at cut
    linarith

end Q473Plus.Effect
