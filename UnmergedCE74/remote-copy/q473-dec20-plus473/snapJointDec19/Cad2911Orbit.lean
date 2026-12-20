import Cad2911

namespace Q473Plus.Cad

variable {G : Type*} [Group G]

theorem cad_orbit_iff_product (D H : Subgroup G) :
    (∀ x y : G ⧸ H, ∃ d ∈ D, d • x = y) ↔
    (∀ g : G, ∃ d ∈ D, ∃ h ∈ H, d * h = g) := by
  constructor
  · intro ht g
    obtain ⟨d, hd, he⟩ := ht (QuotientGroup.mk (1 : G)) (QuotientGroup.mk g)
    change (QuotientGroup.mk (d * 1) : G ⧸ H) = QuotientGroup.mk g at he
    rw [mul_one] at he
    have hr := Quotient.exact he
    change (QuotientGroup.leftRel H).r d g at hr
    rw [QuotientGroup.leftRel_apply] at hr
    exact ⟨d, hd, d⁻¹ * g, hr, mul_inv_cancel_left d g⟩
  · intro hp x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    obtain ⟨u, hu, h, hh, rfl⟩ := hp a
    obtain ⟨v, hv, k, hk, rfl⟩ := hp b
    refine ⟨v * u⁻¹, D.mul_mem hv (D.inv_mem hu), ?_⟩
    change (QuotientGroup.mk (v * u⁻¹ * (u * h)) : G ⧸ H) =
      QuotientGroup.mk (v * k)
    apply Quotient.sound
    change (QuotientGroup.leftRel H).r (v * u⁻¹ * (u * h)) (v * k)
    rw [QuotientGroup.leftRel_apply]
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hh) hk

theorem cad_orbit_index (D H K : Subgroup G) (hk : H ≤ K)
    (ht : ∀ x y : G ⧸ H, ∃ d ∈ D, d • x = y) :
    (∀ x y : G ⧸ K, ∃ d ∈ D, d • x = y) ∧
      (K.comap D.subtype).index = K.index := by
  have hp := (cad_orbit_iff_product D H).mp ht
  constructor
  · apply (cad_orbit_iff_product D K).mpr
    intro g
    obtain ⟨d, hd, h, hh, he⟩ := hp g
    exact ⟨d, hd, h, hk hh, he⟩
  · apply cad_geometric_index D H K hk
    intro g
    obtain ⟨d, hd, h, hh, he⟩ := hp g⁻¹
    exact ⟨h⁻¹, H.inv_mem hh, d⁻¹, D.inv_mem hd,
      by simpa using congrArg Inv.inv he⟩

end Q473Plus.Cad
