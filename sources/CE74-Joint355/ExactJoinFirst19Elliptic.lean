import Q473Plus.Elliptic.Member

namespace Q473Plus.Elliptic.Theta
open Filter Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

theorem elliptic_from_huryn {d : ℕ} (analytic : GeometricUniformisation) (i : Member 1 d)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (primes : Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x}) :
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) ∧
    ∀ p : ℕ, p.Prime →
      ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
        (∀ j, Monotone (a j)) ∧ (∀ k, Function.Periodic (b k) 2) ∧
        ∀ᶠ j in atTop, Nonempty (PrimaryTower i.variety p j ≃+ (∀ k, ZMod (p ^ a j k))) ∧
          ∀ k, (a j k : ℚ) = r k * 2^j + b k j := by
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
  · exact memberTwo analytic i primes.toFinset hp supp
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
    exact (elliptic (p := p) i.variety (actualCoordinates analytic p i)).1

end Q473Plus.Elliptic.Theta
