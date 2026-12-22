import Q473Plus.Effect.MonicBranches
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}
theorem handles.selector (F : GeometricFamily K)
    (i : F.X ≅ Spec (CommRingCat.of S)) (j : F.B ≅ Spec (CommRingCat.of R))
    (φ : R →+* S) (square : i.hom ≫ Spec.map (CommRingCat.ofHom φ) = F.π ≫ j.hom)
    (p : Polynomial R) (hp : p.Monic) (z : S) (hz : p.eval₂ φ z = 0)
    {s : Strata (Smaller (measure P) a)}
    (valid : handles a (F.overBranches
      (i.hom ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift φ z hz)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p))) ≫ j.inv)) s) :
    handles a F (.cover p.natDegree s) := by
  apply handles.monicBranches F p hp j _ _ valid
  rw [Category.assoc,← Spec.map_comp]
  have comp : CommRingCat.ofHom (algebraMap R (AdjoinRoot p)) ≫
      CommRingCat.ofHom (AdjoinRoot.lift φ z hz) = CommRingCat.ofHom φ := by
    ext x
    exact DFunLike.congr_fun (AdjoinRoot.lift_comp_of hz) x
  rw [comp,square]
#print axioms handles.selector
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
