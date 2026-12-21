import MainCoordRestrict101
namespace Q473Plus.Cad
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {I : Ideal R} {J : Ideal S} {K : Ideal T}
theorem ideal_coord_chain101
    (e : R ≃ₗ[R] I) (f : S ≃ₗ[S] J) (g : T ≃ₗ[T] K)
    (r : R →+* S) (s : S →+* T)
    (hr : ∀ t, r (e t : R) = (f (r t) : S))
    (hs : ∀ t, s (f t : S) = (g (s t) : T))
    (x : I) (z : K) :
    (s (r (x : R)) = (z : T) ↔ s (r (e.symm x)) = g.symm z) ∧
    (s (r (e.symm x)) = 0 ↔ s (r (x : R)) = 0) := by
  have hc : ∀ t, (s.comp r) (e t : R) = (g ((s.comp r) t) : T) := by
    intro t
    simp only [RingHom.comp_apply, hr, hs]
  refine ⟨ideal_coord_restrict101 e g (s.comp r) hc x z, ?_⟩
  simpa only [RingHom.comp_apply, map_zero, Submodule.coe_zero] using
    (ideal_coord_restrict101 e g (s.comp r) hc x 0).symm

end Q473Plus.Cad
