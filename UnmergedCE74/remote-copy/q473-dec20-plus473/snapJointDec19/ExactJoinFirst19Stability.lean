import Q473Plus.CoreStability
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact UniformBombieriLang.UniformPoints.PointBounds
variable {g d : ℕ}

theorem core_stability_from_huryn (analytic : GeometricUniformisation) (i : Member g d) (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (primes : Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x}) :
    (∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], coreSpace (actualImage analytic p i) = ⊥ := by
  classical
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := layerFin
  have hp : ∀ p ∈ primes.toFinset, Nat.Prime p := fun p h =>
    (primes.mem_toFinset.mp h).1
  have supp : ∀ p : ℕ, p.Prime → p ∉ primes.toFinset →
      ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    have hd : addOrderOf x ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hx
    rcases (Nat.dvd_prime h).mp hd with he | he
    · simpa [he] using addOrderOf_nsmul_eq_zero x
    · exact False.elim (hm (primes.mem_toFinset.mpr ⟨h,x,dvd_of_eq he.symm⟩))
  constructor
  · intro h p hp'
    letI : ∀ h, Finite (layers i.variety h) := fun h =>
      Finite.of_injective (layerEquiv i.variety h) (layerEquiv i.variety h).injective
    haveI := (stabilizes_iff_finite (layers i.variety) (layers_mono i.variety)
      (exhausts i.variety)).mp h
    exact (primary_core analytic i p faltings (refs p)).mp
      (Finite.of_injective (primaryPart (SolTorsion i.variety) p).subtype Subtype.val_injective)
  · intro h
    apply (stable_iff_primary_finite i.variety primes.toFinset hp supp).mpr
    intro p hm
    letI : Fact p.Prime := ⟨hp p hm⟩
    exact (primary_core analytic i p faltings (refs p)).mpr (h p)
end Q473Plus
