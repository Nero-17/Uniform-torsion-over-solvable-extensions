import ExactJoinLie19Reutenauer
import ExactJoinFirst19Huryn
import ExactJoinFirst19Stability

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge
open UniformBombieriLang.UniformPoints.PointBounds

theorem fixed_laws_stability_graded {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], GradedFreeLieReferences p)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (primes : Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x}) :
    CommonLaw analytic i ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) ∧
    ((∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], coreSpace (actualImage analytic p i) = ⊥) := by
  have r : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p := by
    intro p inst
    exact (refs p).toFreeLie
  obtain ⟨hc,hl⟩ := fixed_laws_from_huryn analytic i faltings r layerFin primes
  exact ⟨hc, hl, core_stability_from_huryn analytic i faltings r layerFin primes⟩

#print axioms fixed_laws_stability_graded
end Q473Plus
