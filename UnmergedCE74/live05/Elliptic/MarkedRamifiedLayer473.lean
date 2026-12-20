import MarkedRestriction2553

namespace Cartier473.MarkedRestriction

variable {R S : Type*} [CommRing R] [CommRing S]

theorem ramified_power_mem (a z u : S) (e j : ℕ)
    (hu : IsUnit u) (ha : a = z ^ e * u) (b : S) :
    b ∈ (Ideal.span ({a} : Set S)) ^ j ↔ z ^ (e * j) ∣ b := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ha, mul_pow, pow_mul]
  constructor
  · exact fun h => dvd_trans (dvd_mul_right _ _) h
  · intro h
    have hunit : u ^ j ∣ (1 : S) := by
      obtain ⟨w, hw⟩ := hu.pow j
      exact ⟨↑(w⁻¹), by rw [← hw, Units.mul_inv]⟩
    obtain ⟨v, hv⟩ := hunit
    obtain ⟨c, hc⟩ := h
    refine ⟨v * c, ?_⟩
    rw [hc, mul_assoc, ← mul_assoc (u ^ j) v c, ← hv, one_mul]

theorem restricted_marked_order (I J : Ideal R) (f : R →+* S)
    (away : J.map f = ⊤) (a z u : S) (e j : ℕ)
    (local_eq : I.map f = Ideal.span ({a} : Set S))
    (hu : IsUnit u) (ha : a = z ^ e * u) (b : S) :
    b ∈ ((I * J) ^ j).map f ↔ z ^ (e * j) ∣ b := by
  rw [restrict_power I J f away j, local_eq]
  exact ramified_power_mem a z u e j hu ha b

theorem restricted_marked_successor (I J : Ideal R) (f : R →+* S)
    (away : J.map f = ⊤) (a z u : S) (e j : ℕ)
    (local_eq : I.map f = Ideal.span ({a} : Set S))
    (hu : IsUnit u) (ha : a = z ^ e * u) (x : ↥(((I * J) ^ j).map f)) :
    z ^ (e * j) ∣ x.val ∧
    (layerMap (I.map f) j (restrictIso I J f away j x) = 0 ↔
      z ^ (e * j + e) ∣ x.val) := by
  refine ⟨(restricted_marked_order I J f away a z u e j local_eq hu ha x.val).mp x.property, ?_⟩
  rw [layer_kernel, restrictIso_val, local_eq, ← Nat.mul_succ]
  exact ramified_power_mem a z u e (j + 1) hu ha x.val

end Cartier473.MarkedRestriction
