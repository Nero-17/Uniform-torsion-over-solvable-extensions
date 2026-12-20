import ExactJoinLie19Reutenauer
import ExactJoinFirst19Complete
import ExactJoinFirst19Member
import Q473Plus.ActualGreatest

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem member_fixed_complete_graded {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], GradedFreeLieReferences p)
    (huryn : HurynFixedVariety) :
    (∀ h, Finite (torsionOver i.variety (solvableLayer i.K h))) ∧
    Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x} ∧
    (∀ p : ℕ, ∀ [Fact p.Prime],
      let H := actualImage analytic p i
      IsGreatest {W | stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W} (coreSpace H) ∧
      IsGreatest {n : ℕ | ∃ W, stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W ∧
        Module.finrank ℚ_[p] W = n} (Module.finrank ℚ_[p] (coreSpace H)) ∧
      ∀ W (hw : stableUnder (rationalAction H) ⊤ W),
        prosolvableOn H W ↔ Group.IsSolvable (residualImage H W hw)) ∧
    CommonLaw analytic i ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) ∧
    ((∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ W,
        ∀ hw : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
          ¬ Group.IsSolvable (residualImage (actualImage analytic p i) W hw.2.1)) := by
  apply member_fixed_complete analytic i faltings _ huryn
  intro p inst
  exact (refs p).toFreeLie

#print axioms member_fixed_complete_graded
end Q473Plus
