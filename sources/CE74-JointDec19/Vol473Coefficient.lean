import Vol473Length
import Vol473Generic
import Vol473Leading

open Module Filter Topology
namespace Q473Plus.Hilbert

theorem marked_coefficient {C : Type} (s : Finset C) (e deg : C → ℕ)
    (K : Type) [Field K] [Algebra ℂ K]
    (A : C → Type) [∀ x, CommRing (A x)] [∀ x, Algebra K (A x)]
    [∀ x, Module.Finite K (A x)] (π : ∀ x, A x)
    (nil : ∀ x ∈ s, π x ^ e x = 0)
    (order : ∀ x ∈ s, ∀ j < e x, π x ^ j ≠ 0)
    (principal : ∀ x ∈ s, ∀ y : A x, ¬ IsUnit y → π x ∣ y)
    (residue : ∀ x ∈ s,
      finrank K (A x ⧸ Ideal.span ({π x} : Set (A x))) = deg x)
    {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, FiniteDimensional ℂ (V k)]
    (L U : ℕ → Submodule ℂ K)
    [∀ k, FiniteDimensional ℂ (L k)] [∀ k, FiniteDimensional ℂ (U k)]
    (r : ℕ) (p a : Polynomial ℝ) (hp : p.natDegree ≤ r) (ha : a.natDegree ≤ r)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (t : ℕ)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) = p.eval (m k : ℝ))
    (lo : ∀ᶠ k in atTop, (finrank ℂ (L k) : ℝ) = a.eval ((m k : ℝ) - t))
    (hi : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) = a.eval ((m k : ℝ) + t))
    (frames : ∀ᶠ k in atTop,
      ∃ read : V k →ₗ[ℂ] (Fin (∑ x ∈ s, finrank K (A x)) → K),
        Function.Injective read ∧
        (∀ f : Fin (∑ x ∈ s, finrank K (A x)) → K,
          (∀ j, f j ∈ L k) → f ∈ LinearMap.range read) ∧
        (∀ v j, read v j ∈ U k))
    (weight : ℝ) (normal : ((r+1).factorial : ℝ) * a.coeff r = weight) :
    ((r+1).factorial : ℝ) * p.coeff r =
      weight * ((∑ x ∈ s, e x * deg x : ℕ) : ℝ) := by
  have mass : (∑ x ∈ s, finrank K (A x)) = ∑ x ∈ s, e x * deg x := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [principal_length K (A x) (π x) (e x) (nil x hx) (order x hx)
      (principal x hx), residue x hx]
  have h := coeff_of_shift_squeeze p a r hp ha m hm t (∑ x ∈ s, finrank K (A x))
  have heq : p.coeff r = ((∑ x ∈ s, finrank K (A x) : ℕ) : ℝ) * a.coeff r := by
    apply h
    filter_upwards [hilbert, lo, hi, frames] with k hv hl hu hf
    obtain ⟨read, hinj, he, hb⟩ := hf
    rw [← hv, ← hl, ← hu]
    exact_mod_cast frame_bounds read hinj (L k) (U k) he hb
  rw [heq, mass, ← normal]
  ring

end Q473Plus.Hilbert
