import Q473Plus.Effect.ChartTuple

namespace Q473Plus.Effect.Payload
variable {S J Ω : Type} [Field S] [Field Ω]

theorem negative_cross_of_transition (h t : J → Sˣ) (ι : S →+* Ω)
    (a : J → S) (H T : J → J → Ω) (e : ℕ) (i : J)
    (hH : ∀ j, H i j * ι (h j : S) = ι (h i : S))
    (hT : ∀ j, T i j * ι (t i : S) = ι (t j : S))
    (ha : ∀ j, ι (a j) = ι (a i) * H i j * T i j ^ e) :
    ∀ j, ι (a j * chartFactor h t (-1,e) i) =
      ι (a i * chartFactor h t (-1,e) j) := by
  intro j
  have hi : ι (h i : S) ≠ 0 := by simp
  have hj : ι (h j : S) ≠ 0 := by simp
  have hp := congrArg (fun x : Ω => x ^ e) (hT j)
  simp only [mul_pow] at hp
  simp [chartFactor, ha j]
  field_simp
  linear_combination (ι (a i) * T i j ^ e * ι (t i : S) ^ e) * (hH j) +
    (ι (a i) * ι (h i : S)) * hp

#print axioms negative_cross_of_transition
end Q473Plus.Effect.Payload
