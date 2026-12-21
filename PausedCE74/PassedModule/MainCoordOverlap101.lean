import Mathlib
namespace Q473Plus.Cad
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {I : Ideal R} {J : Ideal S} {K : Ideal T}
theorem ideal_coord_overlap101
    (e : R ≃ₗ[R] I) (f : S ≃ₗ[S] J) (g : T ≃ₗ[T] K)
    (r : R →+* T) (s : S →+* T)
    (hr : ∀ t, r (e t : R) = (g (r t) : T))
    (hs : ∀ t, s (f t : S) = (g (s t) : T))
    (x : I) (y : J) :
    r (e.symm x) = s (f.symm y) ↔ r (x : R) = s (y : S) := by
  have h₁ : r (x : R) = (g (r (e.symm x)) : T) := by
    simpa only [e.apply_symm_apply] using hr (e.symm x)
  have h₂ : s (y : S) = (g (s (f.symm y)) : T) := by
    simpa only [f.apply_symm_apply] using hs (f.symm y)
  rw [h₁, h₂]
  exact ⟨fun h => congrArg (fun t => (g t : T)) h,
    fun h => g.injective (Subtype.ext h)⟩

end Q473Plus.Cad
