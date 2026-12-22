import Q473Plus.Effect.AffineRegular
namespace Q473Plus.Effect.Payload.CrossChart
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
variable {K R S F : Type} [Field K] [CommRing R] [CommRing S] [Field F]
  [Algebra K R] [Algebra K S] [Algebra K F] [Algebra R F] [Algebra S F] {m : ℕ}

theorem regular_restrict (A : CrossChart K F m) (reg : A.regularFrame R)
    (h : etaleRestriction K R S F) : A.regularFrame S := by
  obtain ⟨_,_,_,_⟩ := h
  obtain ⟨x,t,hx,hu⟩ := reg
  obtain ⟨s,hs⟩ := etale_coordinates_extend S t
  refine ⟨fun i => algebraMap R S (x i),s,fun i =>
    (hx i).trans (IsScalarTower.algebraMap_apply R S F _),?_⟩
  have unit := hu.map (algebraMap R S)
  rw [RingHom.map_det] at unit
  simp_rw [hs]
  exact unit
end Q473Plus.Effect.Payload.CrossChart
