import MarkingInvariantRestrictNative99
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Field E] {P Q : MvPolynomial F E}
  (s : ∀ u : F, rename (fun x => u*x) P = P)
  (t : ∀ u : F, rename (fun x => u*x) Q = Q)
  (h : P ∣ Q)

open AlgebraicGeometry CategoryTheory

theorem marking_spec_overlap99 :
    Spec.map (CommRingCat.ofHom (markingRestrict99 h)) ≫
        (markingSpecIso95 (markingAwayAction97 P s)).inv =
      (markingSpecIso95 (markingAwayAction97 Q t)).inv ≫
        Spec.map (CommRingCat.ofHom (markingInvariantRestrict99 s t h)) := by
  change Spec.map (CommRingCat.ofHom (markingRestrict99 h)) ≫
      Spec.map (markingRingIso95 (markingAwayAction97 P s)).hom =
    Spec.map (markingRingIso95 (markingAwayAction97 Q t)).hom ≫
      Spec.map (CommRingCat.ofHom (markingInvariantRestrict99 s t h))
  rw [← Spec.map_comp,← Spec.map_comp]
  have eq : (markingRingIso95 (markingAwayAction97 P s)).hom ≫
      CommRingCat.ofHom (markingRestrict99 h) =
      CommRingCat.ofHom (markingInvariantRestrict99 s t h) ≫
      (markingRingIso95 (markingAwayAction97 Q t)).hom := by
    ext f
    rfl
  rw [eq]

include s t in
theorem marking_stable_product99 (u : F) :
    rename (fun x => u*x) (P*Q) = P*Q := by
  rw [map_mul,s u,t u]

#print axioms marking_spec_overlap99
end Q473Plus.Lie.Grid.Model
