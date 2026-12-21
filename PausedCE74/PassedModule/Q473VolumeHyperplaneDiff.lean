import TowerVol24Join
open Filter Module
namespace Q473Plus.Cad

theorem hyperplane_section_difference
    {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (mul : U →ₗ[ℂ] V) (res : V →ₗ[ℂ] W)
    (inj : Function.Injective mul) (middle : LinearMap.range mul = LinearMap.ker res)
    (onto : Function.Surjective res) :
    (finrank ℂ V : ℝ) - finrank ℂ U = finrank ℂ W := by
  have h := res.finrank_range_add_finrank_ker
  rw [← middle, LinearMap.range_eq_top.mpr onto, finrank_top,
    ← (LinearEquiv.ofInjective mul inj).finrank_eq] at h
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast h.symm

theorem hyperplane_section_chain (r : ℕ)
    (S : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    (seq : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1)),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          Function.Surjective res) :
    ∀ i < r, ∀ᶠ k in atTop, (finrank ℂ (S i (k+1)) : ℝ) -
      finrank ℂ (S i k) = finrank ℂ (S (i+1) (k+1)) := by
  intro i hi
  filter_upwards [seq i hi] with k hk
  obtain ⟨mul, res, inj, middle, onto⟩ := hk
  exact hyperplane_section_difference mul res inj middle onto

theorem hyperplane_polynomial_chain (r : ℕ)
    (S : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    (seq : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1)),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          Function.Surjective res)
    (p : ℕ → Polynomial ℝ)
    (hilb : ∀ i ≤ r, ∀ᶠ k in atTop, (finrank ℂ (S i k) : ℝ) = (p i).eval (k : ℝ)) :
    ∀ i < r, ∀ᶠ k : ℕ in atTop, (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) =
      (p (i+1)).eval ((k : ℝ)+1) := by
  intro i hi
  have shift : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  filter_upwards [hyperplane_section_chain r S seq i hi, hilb i hi.le,
    shift.eventually (hilb i hi.le), shift.eventually (hilb (i+1) hi)] with k h h₀ h₁ h₂
  rw [h₁, h₀, h₂] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

end Q473Plus.Cad
