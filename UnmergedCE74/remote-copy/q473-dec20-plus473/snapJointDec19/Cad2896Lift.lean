import TowerPeriod26AFiberEquiv
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Q473Plus.Cad

variable {D G : Type*} [Group D] [Group G]

theorem cad_fixed_coset_iff (ρ : D →* G) (H : Subgroup G) (g : G) :
    (∀ d, ρ d • (g : G ⧸ H) = (g : G ⧸ H)) ↔
      ∀ a ∈ ρ.range, g⁻¹ * a * g ∈ H := by
  constructor
  · rintro h a ⟨d, rfl⟩
    have he : (g : G ⧸ H) = ((ρ d * g : G) : G ⧸ H) := (h d).symm
    simpa only [mul_assoc] using (QuotientGroup.eq.mp he)
  · intro h d
    change ((ρ d * g : G) : G ⧸ H) = (g : G ⧸ H)
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    simpa only [mul_assoc] using h (ρ d) ⟨d, rfl⟩

theorem cad_lift_iff_conjugate
    {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (x : R →ₐ[k] k) (ρ : D →* G) (H : Subgroup G)
    (descent : ((S ⧸ Ideal.map (algebraMap R S) (RingHom.ker x.toRingHom)) →ₐ[k] k) ≃
      {q : G ⧸ H // ∀ d, ρ d • q = q}) :
    (∃ p : S →ₐ[k] k, ∀ r, p (algebraMap R S r) = x r) ↔
      ∃ g : G, ∀ a ∈ ρ.range, g⁻¹ * a * g ∈ H := by
  rw [← cad_fiber_point_iff (S := S) x]
  constructor
  · rintro ⟨y⟩
    obtain ⟨q, hq⟩ := descent y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, (cad_fixed_coset_iff ρ H g).mp hq⟩
  · rintro ⟨g, hg⟩
    exact ⟨descent.symm ⟨(g : G ⧸ H), (cad_fixed_coset_iff ρ H g).mpr hg⟩⟩

end Q473Plus.Cad
