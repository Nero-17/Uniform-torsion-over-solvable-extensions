import Mathlib
namespace Cartier473
theorem factorRestrict98 {R S : Type*} [CommRing R] [CommRing S]
    (I J : Ideal R) (a b c u : R) (eq : I * J = Ideal.span {a})
    (hb : b ∈ I) (hc : c ∈ J) (hu : b * c = a * u) (r : R →+* S)
    (unit : IsUnit (r u)) (reg : Function.Injective (fun z : S => r a * z)) :
    Ideal.map r I = Ideal.span {r b} ∧ Function.Injective (fun z : S => r b * z) := by
  obtain ⟨v,hv⟩ := unit
  have vi : (v : S) * (↑(v⁻¹) : S) = 1 := v.val_inv
  have h : r b * r c = r a * (v : S) := by rw [hv,← map_mul,hu,map_mul]
  constructor
  · apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      have mem : x * c ∈ Ideal.span ({a} : Set R) := eq ▸ Ideal.mul_mem_mul hx hc
      obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp mem
      change r x ∈ Ideal.span ({r b} : Set S)
      apply Ideal.mem_span_singleton.mpr
      refine ⟨r t * (↑(v⁻¹) : S),?_⟩
      have hx' : r x * r c = r a * r t := by rw [← map_mul,ht,map_mul]
      apply reg
      change r a * r x = r a * (r b * (r t * (↑(v⁻¹) : S)))
      calc
        _ = (r b * r c) * r x * (↑(v⁻¹) : S) := by
          rw [h,mul_right_comm (r a) (v : S),mul_assoc,vi,mul_one]
        _ = r b * (r x * r c) * (↑(v⁻¹) : S) := by ring
        _ = _ := by rw [hx']; ring
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem r hb))
  · intro x y he
    change r b * x = r b * y at he
    apply reg
    change r a * x = r a * y
    have key (z : S) : r a * z = r b * z * r c * (↑(v⁻¹) : S) := by
      rw [mul_right_comm (r b) z,h,mul_right_comm (r a) (v : S),mul_assoc,vi,mul_one]
    rw [key x,key y,he]
#print axioms factorRestrict98
end Cartier473
