import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem flatLocalFaithful {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g]
    (hg : g.Flat) : g.FaithfullyFlat := by
  letI : Algebra A B := g.toAlgebra
  letI : Module.Flat A B := hg
  letI : IsLocalHom (algebraMap A B) := (inferInstance : IsLocalHom g)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B)

theorem flatStalkInjective {X B : Scheme.{0}} (f : X ⟶ B) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  exact (flatLocalFaithful (f.stalkMap x).hom
    ((Flat.iff_flat_stalkMap f).mp (inferInstance : Flat f) x)).injective

#print axioms flatStalkInjective

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
