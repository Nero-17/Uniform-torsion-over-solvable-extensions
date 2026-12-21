import Local05

namespace Cartier473

theorem c10_colon_of_regular {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (h : R) (reg : Function.Injective (fun t : S => q h * t)) :
    {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R) := by
  ext x
  change q (h * x) = 0 ↔ q x = 0
  rw [map_mul]
  constructor
  · intro hx
    apply reg
    change q h * q x = q h * 0
    rw [hx, mul_zero]
  · intro hx
    rw [hx, mul_zero]

theorem c10_colon_iff_regular {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (surj : Function.Surjective q) (h : R) :
    {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R) ↔
      Function.Injective (fun t : S => q h * t) :=
  ⟨local05 q surj h, c10_colon_of_regular q h⟩

end Cartier473
