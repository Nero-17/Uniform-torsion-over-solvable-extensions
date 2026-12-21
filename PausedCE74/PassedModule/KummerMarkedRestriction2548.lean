import Kummer473CoordinatePower
namespace Q473.Kummer473
variable {R A : Type} [CommRing R] [CommRing A]

theorem markedRestriction2548 (q : R →+* A) (f E : R)
    (he : E * (1 - E) ∈ Ideal.span ({f} : Set R)) (hu : IsUnit (q E)) :
    Ideal.map q (Ideal.span {f} ⊔ Ideal.span {1 - E}) =
      Ideal.span ({q f} : Set A) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp he
  obtain ⟨u, hu'⟩ := hu
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  apply Ideal.mem_span_singleton.mpr
  refine ⟨q a * (↑(u⁻¹) : A), ?_⟩
  have h := congrArg q ha
  rw [map_mul, map_mul, ← hu'] at h
  rw [← mul_assoc, ← h, mul_comm (u : A), mul_assoc, u.mul_inv, mul_one]

theorem markedOutside2548 (q : R →+* A) (f E : R) (hu : IsUnit (q (1 - E))) :
    Ideal.map q (Ideal.span {f} ⊔ Ideal.span {1 - E}) = ⊤ ∧
    Function.Injective (fun t : A => (1 : A) * t) := by
  constructor
  · apply Ideal.eq_top_of_isUnit_mem _ _ hu
    apply Ideal.mem_map_of_mem
    exact (show Ideal.span ({1 - E} : Set R) ≤
      Ideal.span {f} ⊔ Ideal.span {1 - E} from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton _))
  · intro a b h
    simpa using h

theorem markedKummerPowers2548 (q : R →+* A) (f E : R)
    (he : E * (1 - E) ∈ Ideal.span ({f} : Set R)) (hu : IsUnit (q E))
    (t : A) (e : ℕ) (hx : q f = t ^ e) (n : ℕ) :
    Ideal.map q ((Ideal.span {f} ⊔ Ideal.span {1 - E}) ^ n) =
      (Ideal.span ({t} : Set A)) ^ (e * n) := by
  rw [Ideal.map_pow, markedRestriction2548 q f E he hu, pow_mul]
  have h := coordinateCartierRestriction q f t e hx
  rw [Ideal.map_span, Set.image_singleton] at h
  rw [h]
end Q473.Kummer473
