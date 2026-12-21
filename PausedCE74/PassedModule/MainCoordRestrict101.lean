import Mathlib
namespace Q473Plus.Cad
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {I : Ideal R} {J : Ideal S} {K : Ideal T}
theorem ideal_coord_restrict101
    (e : R ≃ₗ[R] I) (f : S ≃ₗ[S] J) (r : R →+* S)
    (nat : ∀ t, r (e t : R) = (f (r t) : S))
    (x : I) (y : J) :
    r (x : R) = (y : S) ↔ r (e.symm x) = f.symm y := by
  have h : r (x : R) = (f (r (e.symm x)) : S) := by
    simpa only [e.apply_symm_apply] using nat (e.symm x)
  rw [h]
  constructor
  · intro he
    apply f.injective
    rw [f.apply_symm_apply]
    exact Subtype.ext he
  · intro he
    rw [he, f.apply_symm_apply]

end Q473Plus.Cad
