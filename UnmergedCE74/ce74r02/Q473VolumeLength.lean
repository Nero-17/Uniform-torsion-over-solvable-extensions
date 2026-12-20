import Mathlib

open Module
namespace Q473Plus.Cad

/-- Compute the generic dimension of the finite pushforward from the
successive residue quotients of each marked local factor. -/
theorem volume_marked_push_length {K : Type*} [Field K]
    {C : Type*} (marked : Finset C) (e deg : C → ℕ)
    (V : ↥marked → ℕ → Type*) [∀ c j, AddCommGroup (V c j)]
    [∀ c j, Module K (V c j)] [∀ c j, FiniteDimensional K (V c j)]
    (L : ↥marked → Type*) [∀ c, Field (L c)] [∀ c, Algebra K (L c)]
    [∀ c, FiniteDimensional K (L c)]
    (degree : ∀ c, finrank K (L c) = deg c.val)
    (zero : ∀ c, finrank K (V c 0) = 0)
    (residue : ∀ c j, j < e c.val → V c (j+1) →ₗ[K] L c)
    (onto : ∀ c j h, Function.Surjective (residue c j h))
    (kernel : ∀ c j h, LinearMap.ker (residue c j h) ≃ₗ[K] V c j)
    {F : Type*} [AddCommGroup F] [Module K F]
    (factors : F ≃ₗ[K] (∀ c : ↥marked, V c (e c.val))) :
    finrank K F = ∑ c ∈ marked, e c * deg c := by
  classical
  have length (c : ↥marked) (j : ℕ) (hj : j ≤ e c.val) :
      finrank K (V c j) = j * deg c.val := by
    induction j with
    | zero => rw [zero c, zero_mul]
    | succ j ih =>
      have h : j < e c.val := hj
      have add := (residue c j h).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (onto c j h), finrank_top,
        (kernel c j h).finrank_eq, degree c, ih (Nat.le_of_lt h)] at add
      rw [← add, Nat.succ_mul, Nat.add_comm]
  rw [factors.finrank_eq, Module.finrank_pi_fintype]
  calc
    _ = ∑ c : ↥marked, e c.val * deg c.val :=
      Finset.sum_congr rfl fun c _ => length c _ le_rfl
    _ = _ := Finset.sum_attach marked (fun c => e c * deg c)

#print axioms volume_marked_push_length
end Q473Plus.Cad
