import ExactJoinFirst19Residual

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

/-- Huryn, arXiv:2510.24588v2, Theorem 1.1(a,b), for a single variety.
The geometric factor condition uses the original Q473 definition. -/
def HurynFixedVariety : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    NoGeometricCMFactor A →
    (∀ h, Finite (torsionOver A (solvableLayer K h))) ∧
    Set.Finite {x : SolTorsion A | (addOrderOf x).Prime}

theorem member_fixed_laws {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (huryn : HurynFixedVariety) :
    CommonLaw analytic i ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) ∧
    ((∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ W,
        ∀ hw : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
          ¬ Group.IsSolvable (residualImage (actualImage analytic p i) W hw.2.1)) := by
  obtain ⟨fin,points⟩ := huryn i.K i.variety i.nonCM
  obtain ⟨law,total⟩ := common_from_prime_points analytic i faltings refs fin points
  exact ⟨law,total,stabilization_from_prime_points analytic i faltings refs fin points⟩

end Q473Plus
