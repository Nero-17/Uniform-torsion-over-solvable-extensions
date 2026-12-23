import Mathlib

namespace Q473.ClosedReturn2106

/-- F n and U n denote valuation at least n and strictly above n.
W packages the extension and the three witnesses together. -/
theorem transfer {G W : Type*} [AddCommGroup G]
    (F U : ℤ → AddSubgroup G) (dec : Antitone F)
    (strict : ∀ i, F (i+1) ≤ U i)
    (c t : ℤ) (bounded : W → ℤ → Prop)
    (L L' R R' H H' : W → G)
    (ind : ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L' w ∉ U s ∧ R' w ∈ F (10*s) ∧ H' w ∈ F (4*s))
    (change : ∀ w s, 1 ≤ s → s ≤ c*(t+1) → bounded w s →
      L w - L' w ∈ F (20*c*(t+1)-2*s) ∧
      R w - R' w ∈ F (20*c*(t+1)-2*s) ∧
      H w - H' w ∈ F (20*c*(t+1)-2*s)) :
    ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L w ∉ U s ∧ R w ∈ F (10*s) ∧ H w ∈ F (4*s) := by
  obtain ⟨w,s,hs,hc,hb,hl,hr,hh⟩ := ind
  obtain ⟨dl,dr,dh⟩ := change w s hs hc hb
  have depth : 10*s ≤ 20*c*(t+1)-2*s := by
    rw [mul_assoc 20 c (t+1)]
    omega
  refine ⟨w,s,hs,hc,hb,?_,?_,?_⟩
  · intro bad
    have d := strict s (dec (show s+1 ≤ 20*c*(t+1)-2*s by omega) dl)
    apply hl
    simpa only [sub_sub_cancel] using (U s).sub_mem bad d
  · simpa only [sub_add_cancel] using (F (10*s)).add_mem (dec depth dr) hr
  · have h : 4*s ≤ 20*c*(t+1)-2*s := by omega
    simpa only [sub_add_cancel] using (F (4*s)).add_mem (dec h dh) hh

end Q473.ClosedReturn2106
