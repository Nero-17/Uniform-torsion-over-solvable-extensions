import Mathlib
namespace Q473Plus.Dominance
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

theorem spec_fiber_dim (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
    (p : PrimeSpectrum A) :
    topologicalKrullDim ↥((Spec.map (CommRingCat.ofHom (algebraMap A S))) ⁻¹' {p}) =
      ringKrullDim (p.asIdeal.ResidueField ⊗[A] S) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A S))
  let e : f.fiber p ≅ Spec (CommRingCat.of (p.asIdeal.ResidueField ⊗[A] S)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso A S p)
  exact (IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo p).symm.isHomeomorph).trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := p.asIdeal.ResidueField ⊗[A] S)))

#print axioms spec_fiber_dim
end Q473Plus.Dominance
