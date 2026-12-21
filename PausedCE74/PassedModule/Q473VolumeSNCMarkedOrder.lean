import Q473VolumeMarkedEquation
import Q473VolumeMarkedIdealPower

namespace Q473Plus.Cad

theorem volume_snc_marked_exact_order {R S : Type} [CommRing R] [CommRing S]
    [IsDomain S] (φ : R →+* S) (x : R) (z : S) (hz : z ≠ 0)
    (marked : Prop) (hm : marked) (u : Sˣ) (e m : ℕ)
    (ram : φ x = z ^ e * (u : S)) (a : S) (ha : ¬ z ∣ a) :
    z ^ (m * e) ∣ φ (markedLocalEquation marked x ^ m) * a ∧
    ¬ z ^ (m * e + 1) ∣ φ (markedLocalEquation marked x ^ m) * a := by
  have ideals : Ideal.span ({φ (markedLocalEquation marked x ^ m)} : Set S) =
      Ideal.span ({z ^ (m * e)} : Set S) := by
    rw [Nat.mul_comm m e]
    simpa only [markedLocalEquation, if_pos hm] using
      volume_marked_full_thickness φ x z u e m (ram.trans (mul_comm _ _))
  have left : z ^ (m * e) ∣ φ (markedLocalEquation marked x ^ m) := by
    rw [← Ideal.mem_span_singleton, ← ideals]
    exact Ideal.subset_span (Set.mem_singleton _)
  have right : φ (markedLocalEquation marked x ^ m) ∣ z ^ (m * e) := by
    rw [← Ideal.mem_span_singleton, ideals]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨dvd_mul_of_dvd_left left _, fun h => ha ?_⟩
  have h' := dvd_trans h (mul_dvd_mul right (dvd_refl a))
  rw [pow_succ] at h'
  obtain ⟨b, hb⟩ := h'
  refine ⟨b, mul_left_cancel₀ (pow_ne_zero (m * e) hz) ?_⟩
  rw [hb, mul_assoc]

theorem volume_snc_unmarked_order {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) (marked : Prop) (hm : ¬ marked) (m : ℕ) (a : S) :
    φ (markedLocalEquation marked x ^ m) * a = a := by
  simp [markedLocalEquation, hm]

end Q473Plus.Cad
