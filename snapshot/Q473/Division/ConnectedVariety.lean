import Q473.Division.ClosedVariety
import Q473.Division.SmoothLaw

/-! The only connectedness input here concerns arbitrary smooth proper
schemes with a rational point. Smoothness itself follows from the group law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473.Division

def GeometricConnectedAtPoint : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (Y : Over (Spec (.of k))),
    IsProper Y.hom → Smooth Y.hom → ConnectedSpace Y.left →
    (Over.mk (𝟙 (Spec (.of k))) ⟶ Y) → GeometricallyConnected Y.hom

theorem cartierConnected_of_connected (h : GeometricConnectedAtPoint) :
    CartierConnected := by
  intro k _ _ Y hp hr hc G
  letI := G.groupLaw (Over.mk (𝟙 (Spec (.of k))))
  have hs := G.smooth
  exact ⟨hs, h k Y hp hs hc 0⟩

variable {K : Type} [Field K] [NumberField K]
theorem closedSubgroupVariety_of_connected (A : AbelianVariety K)
    (h : GeometricConnectedAtPoint) : ClosedSubgroupVariety A :=
  closedSubgroupVariety_of_cartier A (cartierConnected_of_connected h)

theorem stableCMImageModel_of_connected (A : AbelianVariety K)
    (comparison : ∀ (L : Type) [Field L] [NumberField L],
      (∀ X : AbelianVariety L, AnalyticUniformisation X) ∧
      ∀ X : AbelianVariety (AlgebraicClosure L), AnalyticUniformisation X)
    (split : PoincareSplitting A) (h : GeometricConnectedAtPoint) :
    StableCMImageModel A :=
  stableCMImageModel_of_cartier A comparison split (cartierConnected_of_connected h)

end Q473.Division

