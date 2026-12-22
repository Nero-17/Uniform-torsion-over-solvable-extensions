import Q473Plus.Cad.InvariantOrbit

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Cad

variable {G R L : Type} [Group G] [Finite G] [CommRing R] [Algebra ℚ R]
  [Field L] [Algebra ℚ L]

theorem spec_orbit (σ : G →* (R ≃ₐ[ℚ] R)) (x y : R →ₐ[ℚ] L) :
    Spec.map (CommRingCat.ofHom x.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (invariantAlgebra σ) R)) =
    Spec.map (CommRingCat.ofHom y.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (invariantAlgebra σ) R)) ↔
    ∃ g : G, ∀ r, x (σ g r) = y r := by
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    apply invariant_orbit σ x y
    intro r
    exact congrArg (fun f : CommRingCat.of (invariantAlgebra σ) ⟶ CommRingCat.of L => f r) h
  · rintro ⟨g,hg⟩
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change x r.val = y r.val
    exact (congrArg x (r.property g)).symm.trans (hg r.val)

end Q473Plus.Cad

