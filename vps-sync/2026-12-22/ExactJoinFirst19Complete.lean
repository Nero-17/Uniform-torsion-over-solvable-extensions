import ExactJoinFirst19Member
import Q473Plus.ActualGreatest

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem member_fixed_complete {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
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
  obtain ⟨fin,points⟩ := huryn i.K i.variety i.nonCM
  refine ⟨fin,support_from_prime_points i points,?_,member_fixed_laws analytic i faltings refs huryn⟩
  intro p inst
  exact actual_greatest analytic p i

end Q473Plus
