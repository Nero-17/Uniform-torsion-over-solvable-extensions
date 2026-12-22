import Q473Plus.Effect.BranchFiberDimension
import Q473Plus.Effect.BranchSelector
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]
theorem chart_factor (F : GeometricFamily k)
    (i : F.X ≅ Spec (CommRingCat.of S)) (j : F.B ≅ Spec (CommRingCat.of R))
    (φ : R →+* S) (square : i.hom ≫ Spec.map (CommRingCat.ofHom φ) = F.π ≫ j.hom)
    (p : Polynomial R) (z : S) (hz : p.eval₂ φ z = 0)
    {n : ℕ} (bd : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < n) :
    let B := F.overBranches
      (i.hom ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift φ z hz)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p))) ≫ j.inv)
    ∀ b, topologicalKrullDim ↥(B.π ⁻¹' {b}) < n := by
  apply F.overBranches_fibre_dim _ _ _ bd
  rw [Category.assoc,← Spec.map_comp_assoc]
  have comp : CommRingCat.ofHom (algebraMap R (AdjoinRoot p)) ≫
      CommRingCat.ofHom (AdjoinRoot.lift φ z hz) = CommRingCat.ofHom φ := by
    ext x
    exact DFunLike.congr_fun (AdjoinRoot.lift_comp_of hz) x
  rw [comp,← Category.assoc,square,Category.assoc,j.hom_inv_id,Category.comp_id]
#print axioms chart_factor
end Q473Plus.Effect.Payload.GeometricFamily
