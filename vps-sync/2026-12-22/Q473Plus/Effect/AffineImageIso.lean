import Q473Plus.Effect.OpenImage
import Mathlib.AlgebraicGeometry.AffineScheme
namespace Q473Plus.Effect.Payload.GeometricFamily
open AlgebraicGeometry CategoryTheory PrimeSpectrum
variable {R S : CommRingCat.{0}} {K : Type} [Field K]
noncomputable def affineSource (f : R ⟶ S) (t : Spec R ⟶ Spec (CommRingCat.of K))
    (base : Set (Spec R)) (total : Set (Spec S)) : GeometricFamily K :=
  ⟨Spec S, Spec R, Spec.map f, t, base, total⟩

theorem principal_le (f : R ⟶ S) (r : R) (s : S) (hd : f.hom r ∣ s) :
    basicOpen s ≤ Spec.map f ⁻¹ᵁ basicOpen r := by
  obtain ⟨a,rfl⟩ := hd
  rw [basicOpen_mul]
  exact inf_le_left.trans (comap_basicOpen f.hom r).symm.le

set_option backward.isDefEq.respectTransparency false in
noncomputable def affineOpenImageIso (f : R ⟶ S) (t : Spec R ⟶ Spec (CommRingCat.of K))
    (base : Set (Spec R)) (total : Set (Spec S))
    (r : R) (s : S) (hd : f.hom r ∣ s)
    (i : Localization.Away r →+* Localization.Away s)
    (hi : i.comp (algebraMap R _) = (algebraMap S _).comp f.hom) :
    Arrow.mk ((affineSource f t base total).openImage (basicOpen s) (basicOpen r)
      (principal_le f r s hd)).π ≅ Arrow.mk (Spec.map (CommRingCat.ofHom i)) := by
  change Arrow.mk ((Spec.map f).resLE (basicOpen r) (basicOpen s) (principal_le f r s hd)) ≅ _
  refine Arrow.isoMk (basicOpenIsoSpecAway s) (basicOpenIsoSpecAway r) ?_
  have eq : CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫
      CommRingCat.ofHom i = f ≫ CommRingCat.ofHom (algebraMap S (Localization.Away s)) := by
    exact CommRingCat.hom_ext hi
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))]
  simp only [Arrow.mk_hom, Category.assoc, ← Spec.map_comp]
  simp [eq]
#print axioms affineOpenImageIso
end Q473Plus.Effect.Payload.GeometricFamily
