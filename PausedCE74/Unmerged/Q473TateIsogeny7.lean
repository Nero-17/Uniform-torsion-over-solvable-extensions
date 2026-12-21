import Q473TateActual7

namespace Q473Plus.Cad.Fiber7

/-- A residue-field point of each fibre can be evaluated over the
algebraically closed base. The field and point may depend on the target. -/
theorem geometric_three_divisible
    (K : Type*) [Field K] [IsAlgClosed K]
    {M : Type*} [AddCommGroup M]
    (E : M → Type*) [∀ x, Field (E x)] [∀ x, Algebra K (E x)]
    [∀ x, FiniteDimensional K (E x)]
    (evaluate : ∀ x : M, (E x →ₐ[K] K) → M)
    (fibre : ∀ (x : M) (u : E x →ₐ[K] K), (3 : ℕ) • evaluate x u = x) :
    Function.Surjective (fun y : M => (3 : ℕ) • y) := by
  intro x
  let u : E x →ₐ[K] K := IsAlgClosed.lift
  exact ⟨evaluate x u, fibre x u⟩

theorem geometric_levelOne
    (K : Type*) [Field K] [IsAlgClosed K]
    {M : Type*} [AddCommGroup M]
    (E : M → Type*) [∀ x, Field (E x)] [∀ x, Algebra K (E x)]
    [∀ x, FiniteDimensional K (E x)]
    (evaluate : ∀ x : M, (E x →ₐ[K] K) → M)
    (fibre : ∀ (x : M) (u : E x →ₐ[K] K), (3 : ℕ) • evaluate x u = x) :
    Function.Surjective (fun x : compatible 3 M => x.val 1) :=
  levelOne_surjective (geometric_three_divisible K E evaluate fibre)

end Q473Plus.Cad.Fiber7
