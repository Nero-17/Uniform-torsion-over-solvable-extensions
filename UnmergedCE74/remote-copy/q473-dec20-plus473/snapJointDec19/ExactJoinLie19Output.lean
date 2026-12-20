import ExactJoinLie19GridPrimary
import ExactJoinLie19EffectiveOutput
import ExactJoinLie19Slope

namespace Q473Plus.Lie
open Grid.Model Q473Plus.Exact Q473Plus.Exact.Words
open Q473.Main Q473.DepthBridge Q473.PrimeBridge Q473.Variety Q473.Fields

theorem greenberg_output_from_grid (levi : LeviReference) (white : WhiteheadReference)
    (C : ℕ → ℕ → ℕ) (D g d : ℕ)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (ps : Supported g d (primeCutoff C D g d))
    (localData : ∀ (p : ℕ) [Fact p.Prime], p ≤ primeCutoff C D g d →
      FreeLieReferences p ∧
      ∃ (E : ∀ i : Member g d, LayerCoordinates p (Fin (2*g)) i.variety.Points)
        (S : Member g d → Set (Mat (2*g) p)),
      (∀ i, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S i)
        (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range)
        (p : ℤ_[p]) (primaryDepth C D g d p)
        (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r) ∧
      (∀ i, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
        FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
        ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S i) (Nat.log p D))))
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → primeCutoff C D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        greenberg_layerBound (decomposition_of_references levi white) C D g d h ∧
      greenberg_layerBound (decomposition_of_references levi white) C D g d h ≤
        2^(greenberg_growthCoefficient (decomposition_of_references levi white) C D g d * 2^h) := by
  refine greenberg_effective_output (decomposition_of_references levi white)
    C D g d analytic ps ?_ i
  intro h p hp hle
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ref,E,S,sand,frame⟩ := localData p hle
  exact greenberg_grid_primary _ C D h ref E S sand frame

#print axioms Grid.generic_minors
#print axioms Grid.greenbergPrecision_spec
#print axioms Grid.Model.greenberg_rep_lift
#print axioms Grid.Model.greenberg_grid_primary
#print axioms greenberg_effective_output
#print axioms greenberg_output_from_grid

end Q473Plus.Lie
