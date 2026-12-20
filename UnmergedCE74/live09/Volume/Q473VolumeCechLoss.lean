import Q473VolumeCohomologyLoss
open Filter Topology Module
namespace Q473Plus.Cad

theorem volume_cech_quotient_zero {A B D : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] (d : B →ₗ[ℂ] D)
    (b : A →ₗ[ℂ] LinearMap.ker d)
    (solve : ∀ y : B, d y = 0 → ∃ x, (b x).val = y) :
    Subsingleton ((LinearMap.ker d) ⧸ LinearMap.range b) := by
  have zero : ∀ y : (LinearMap.ker d) ⧸ LinearMap.range b, y = 0 := by
    intro y
    obtain ⟨v, rfl⟩ := (LinearMap.range b).mkQ_surjective y
    obtain ⟨x, hx⟩ := solve v.val (LinearMap.mem_ker.mp v.property)
    have hv : v ∈ LinearMap.range b := ⟨x, Subtype.ext hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem volume_cech_factorial_loss {J : Type} [Fintype J] (r : ℕ)
    (S A B D : J → ℕ → ℕ → Type)
    [∀ a i k, AddCommGroup (S a i k)] [∀ a i k, Module ℂ (S a i k)]
    [∀ a i k, AddCommGroup (A a i k)] [∀ a i k, Module ℂ (A a i k)]
    [∀ a i k, AddCommGroup (B a i k)] [∀ a i k, Module ℂ (B a i k)]
    [∀ a i k, AddCommGroup (D a i k)] [∀ a i k, Module ℂ (D a i k)]
    [∀ a i k, FiniteDimensional ℂ (S a i k)]
    (δ₁ : ∀ a i k, B a i k →ₗ[ℂ] D a i k)
    (δ₀ : ∀ a i k, A a i k →ₗ[ℂ] LinearMap.ker (δ₁ a i k))
    (solve : ∀ a i, i < r → ∀ᶠ k in atTop,
      ∀ y, δ₁ a i k y = 0 → ∃ x, (δ₀ a i k x).val = y)
    (seq : ∀ a i, i < r → ∀ᶠ k in atTop,
      ∃ (mul : S a i k →ₗ[ℂ] S a i (k+1))
        (res : S a i (k+1) →ₗ[ℂ] S a (i+1) (k+1))
        (δ : S a (i+1) (k+1) →ₗ[ℂ] ((LinearMap.ker (δ₁ a i k)) ⧸ LinearMap.range (δ₀ a i k))),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          LinearMap.range res = LinearMap.ker δ)

    (p : J → ℕ → Polynomial ℝ)
    (hilb : ∀ a i, i ≤ r → ∀ᶠ k in atTop,
      (finrank ℂ (S a i k) : ℝ) = (p a i).eval (k : ℝ))
    (bound : ∀ a i, i ≤ r → (p a i).natDegree ≤ r - i)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n a, (error n a).degree < (r : WithBot ℕ))
    (d : ℕ → ℕ)
    (mass : ∀ a, Tendsto (fun n => (rank n a : ℝ) / d n) atTop (𝓝 0)) :
    let q := fun n a => Polynomial.C (rank n a : ℝ) * p a 0 + error n a
    ∀ᶠ k : ℕ in atTop,
      (∀ n, (∑ a, ((r+1).factorial : ℝ) * (q n a).coeff r) =
        (r + 1 : ℝ) * ∑ a, (finrank ℂ (S a r k) : ℝ) * rank n a) ∧
      Tendsto (fun n => (∑ a, ((r+1).factorial : ℝ) * (q n a).coeff r) / d n)
        atTop (𝓝 0) := by
  refine volume_cohomology_factorial_loss r S
    (fun a i k => (LinearMap.ker (δ₁ a i k)) ⧸ LinearMap.range (δ₀ a i k))
    seq ?_ p hilb bound rank error small d mass
  intro a i hi
  filter_upwards [solve a i hi] with k hk
  exact volume_cech_quotient_zero (δ₁ a i k) (δ₀ a i k) hk

#print axioms volume_cech_factorial_loss
end Q473Plus.Cad
