import MarkingStableOpenNative96
import MarkingAwayActionNative97
import MarkingInvariantSpecNative95
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E]

open AlgebraicGeometry CategoryTheory

theorem marking_stable_spec97 (v : ↥(regularFree91 F E)) :
    ∃ (P : MvPolynomial F E) (stable : ∀ u : F, rename (fun x => u*x) P = P),
      eval v.val P = 1 ∧
      (∀ w : F → E, eval w P ≠ 0 → w ∈ regularFree91 F E) ∧
      Nonempty (Spec (CommRingCat.of ↥(markingInvariant95 (markingAwayAction97 P stable))) ≅
        Spec (CommRingCat.of (Localization.Away P))) := by
  obtain ⟨P,hv,hs,stable⟩ := marking_stable_open96 v
  exact ⟨P,stable,hv,hs,⟨markingSpecIso95 (markingAwayAction97 P stable)⟩⟩

#print axioms marking_stable_spec97
end Q473Plus.Lie.Grid.Model
