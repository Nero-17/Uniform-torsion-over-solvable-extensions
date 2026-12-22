import ExactJoinFirst19PrimePoints
import Q473Plus.Exact.CoreSimple
import Q473Plus.ActualGreatest

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem stabilization_from_prime_points {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (fin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (points : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    (∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
    ∀ p : ℕ, ∀ [Fact p.Prime], ∀ W,
      ∀ hw : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
        ¬ Group.IsSolvable (residualImage (actualImage analytic p i) W hw.2.1) := by
  refine (core_stability_from_huryn analytic i faltings refs fin
    (support_from_prime_points i points)).trans ?_
  apply forall_congr'
  intro p
  apply forall_congr'
  intro inst
  letI : Fact p.Prime := inst
  let H := actualImage analytic p i
  letI : CompactSpace H := compact_actual analytic p i
  refine (core_simple H).trans ?_
  apply forall_congr'
  intro W
  apply forall_congr'
  intro hw
  exact not_congr (constituent_solvable H W hw.2.1)

end Q473Plus
