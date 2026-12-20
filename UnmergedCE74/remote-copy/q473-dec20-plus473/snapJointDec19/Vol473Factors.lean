import Vol473Extension

namespace Q473Plus.Cad
open scoped Classical

/-- The boundary, finite correction and marked ideal contribute to the
same local coefficient, with orders measured against the same equation. -/
theorem vol473OrderOfFactors {R T : Type*} [CommRing R]
    (z : R) (f : T → R) (m : ℕ)
    (ε e s w : ℝ) (finite marked : Prop)
    (hε : 0 < ε) (he : 1 ≤ e) (hs : 0 < s) (hw : 0 ≤ w)
    (rule : ε * w < 1 → (if finite then e < s else ε * e * w < 1) → marked)
    (a b c : ℕ) (boundary : (m : ℝ) * (ε * e * w) ≤ a)
    (correction : finite → ε * w < 1 → (m : ℝ) * (e / s) ≤ b)
    (ideal : marked → (m : ℝ) * e ≤ c)
    (supply : ∀ t, ∃ p q r : R, z ^ a ∣ p ∧ z ^ b ∣ q ∧ z ^ c ∣ r ∧ p * q * r ∣ f t) :
    vol473LocalOrder z f m := by
  refine .inr ⟨ε,e,s,w,finite,marked,hε,he,hs,hw,rule,?_⟩
  intro t
  obtain ⟨p,q,r,hp,hq,hr,hf⟩ := supply t
  refine ⟨a+b+c, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact dvd_trans (mul_dvd_mul (mul_dvd_mul hp hq) hr) hf
  · rw [mul_add, mul_add, Nat.cast_add, Nat.cast_add]
    refine add_le_add (add_le_add boundary ?_) ?_
    · split
      · rename_i h
        exact correction h.1 h.2
      · simp
    · split
      · exact ideal ‹marked›
      · simp

end Q473Plus.Cad
