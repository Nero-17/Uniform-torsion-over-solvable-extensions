import Q473Plus.CommonLaw
import Q473Plus.ActualLaws

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem fixed_laws_from_huryn {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (layers : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (primes : Set.Finite {p : ℕ | p.Prime ∧
      ∃ x : SolTorsion i.variety, p ∣ addOrderOf x}) :
    CommonLaw analytic i ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  classical
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := layers
  have hp : ∀ p ∈ primes.toFinset, Nat.Prime p := fun p h =>
    (primes.mem_toFinset.mp h).1
  have supp : ∀ p : ℕ, p.Prime → p ∉ primes.toFinset →
      ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    have hd : addOrderOf x ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hx
    rcases (Nat.dvd_prime h).mp hd with he | he
    · simpa [he] using addOrderOf_nsmul_eq_zero x
    · exact False.elim (hm (primes.mem_toFinset.mpr ⟨h,x,dvd_of_eq he.symm⟩))
  refine ⟨common_law analytic i faltings refs primes.toFinset hp supp, ?_⟩
  have spectra (p : ℕ) (h : p ∈ primes.toFinset) : LocalSpectrum i.variety p := by
    letI : Fact p.Prime := ⟨hp p h⟩
    letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
    exact actual_spectrum analytic i faltings (refs p)
  apply logLaw_congr (fixed_law i.variety primes.toFinset hp supp spectra)
  apply Filter.Eventually.of_forall
  intro h
  rw [Nat.card_congr (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).toEquiv]

end Q473Plus
