import Q473Plus.Elliptic.Member
import Q473Plus.Elliptic.Logarithm
import Q473Plus.Elliptic.Open

namespace Q473Plus.Elliptic
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Both root groups come from the same principal lattice. The depth
loss e is retained throughout, also at the prime two. -/
theorem stable587 (W : Submodule ℚ_[p] (ℚ_[p] × ℚ_[p]))
    (B D : ℕ → Subgroup G) (e n : ℕ) (hn : 0 < n)
    (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, ⁅D j,D j⁆ ≤ D (j+1))
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p])
    (principal : ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin 2) (Fin 2) ℚ_[p],
      (∀ i j, ‖X i j‖ ≤ 1) → (1 + (p : ℚ_[p])^k • X).det = 1 →
      ∃ g ∈ B k, ρ g = 1 + (p : ℚ_[p])^k • X)
    (stable : ∀ g ∈ D 0, ∀ v ∈ W,
      (ρ g 0 0 * v.1 + ρ g 0 1 * v.2, ρ g 1 0 * v.1 + ρ g 1 1 * v.2) ∈ W) :
    (W = ⊥ ∨ W = ⊤) ∧
    ∀ j, Submodule.span ℚ_[p] (Submodule.span ℤ_[p]
      ((logCoordinates ∘ ρ) '' (D j : Set G)) : Set (Triple ℚ_[p])) = ⊤ := by
  refine ⟨?_, principalLogFull B D e n hn start lombardo derived ρ principal⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hc : (p : ℚ_[p])^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  apply irreducible W _ hc
  · obtain ⟨g,hg,hρ⟩ := principal n hn !![0,1;0,0]
      (by intro i j; fin_cases i <;> fin_cases j <;> simp)
      (by simp [Matrix.det_fin_two])
    intro v hv
    simpa [hρ] using stable g (start hg) v hv
  · obtain ⟨g,hg,hρ⟩ := principal n hn !![0,0;1,0]
      (by intro i j; fin_cases i <;> fin_cases j <;> simp)
      (by simp [Matrix.det_fin_two])
    intro v hv
    simpa [hρ,add_comm] using stable g (start hg) v hv

end Q473Plus.Elliptic

namespace Q473Plus.Elliptic.Theta
open Filter Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

theorem memberAllPrimes587 {d : ℕ} (analytic : GeometricUniformisation) (i : Member 1 d)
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
