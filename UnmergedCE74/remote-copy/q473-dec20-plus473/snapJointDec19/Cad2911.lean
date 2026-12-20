import Mathlib

namespace Q473Plus.Cad
open Filter

variable {G : Type*} [Group G]

theorem cad_geometric_index (D H K : Subgroup G) (hk : H ≤ K)
    (hs : ∀ g : G, ∃ h ∈ H, ∃ d ∈ D, h * d = g) :
    (K.comap D.subtype).index = K.index := by
  let f : (D ⧸ K.comap D.subtype) → (G ⧸ K) :=
    Quotient.lift (fun d : D => QuotientGroup.mk (d : G)) (by
      intro a b hab
      apply Quotient.sound
      change (QuotientGroup.leftRel (K.comap D.subtype)).r a b at hab
      change (QuotientGroup.leftRel K).r (a : G) (b : G)
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    change (QuotientGroup.mk (a : G) : G ⧸ K) = QuotientGroup.mk (b : G) at hab
    have hr := Quotient.exact hab
    apply Quotient.sound
    change (QuotientGroup.leftRel K).r (a : G) (b : G) at hr
    change (QuotientGroup.leftRel (K.comap D.subtype)).r a b
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    exact hr
  have hu : Function.Surjective f := by
    intro x
    refine Quotient.inductionOn x ?_
    intro g
    obtain ⟨h, hh, d, hd, he⟩ := hs g⁻¹
    refine ⟨QuotientGroup.mk (⟨d⁻¹, D.inv_mem hd⟩ : D), ?_⟩
    change (QuotientGroup.mk d⁻¹ : G ⧸ K) = QuotientGroup.mk g
    apply Quotient.sound
    change (QuotientGroup.leftRel K).r d⁻¹ g
    rw [QuotientGroup.leftRel_apply, ← inv_inv g, ← he]
    simpa [mul_assoc] using K.inv_mem (hk hh)
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hu⟩)

theorem cad_high_geometric_levels (D H : Subgroup G) (K : ℕ → Subgroup G)
    (hk : ∀ j, H ≤ K j)
    (hs : ∀ g : G, ∃ h ∈ H, ∃ d ∈ D, h * d = g)
    (growth : Tendsto (fun j => (K j).index) atTop atTop)
    (bound : ℕ) :
    ∀ᶠ j in atTop, bound ≤ ((K j).comap D.subtype).index := by
  filter_upwards [growth.eventually (eventually_ge_atTop bound)] with j hj
  rw [cad_geometric_index D H (K j) (hk j) hs]
  exact hj

end Q473Plus.Cad
