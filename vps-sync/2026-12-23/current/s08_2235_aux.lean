import Mathlib

namespace Q473.LogGrowth2235

/-- The log series on the same vector. The analytic input supplies the
divided terms and their integrality on fixed vectors. -/
theorem log_fixed {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    (M : AddSubgroup V) (closed : IsClosed (M : Set V))
    (v : V) (g X : V → V) (term : ℕ → V → V)
    (series : HasSum (fun i => term i v) (X v))
    (integral : ∀ i, g v - v ∈ M → term i v ∈ M)
    (fixed : g v - v ∈ M) : X v ∈ M := by
  apply closed.mem_of_tendsto series
  exact Filter.Eventually.of_forall fun s => M.sum_mem fun i _ => integral i fixed

/-- Paper lines 2235–2240. The growth input is in witness form, with
depth measured on a single coordinate of the original vector. -/
theorem bound {V L J : Type*} [AddCommGroup V] [TopologicalSpace V]
    (M : AddSubgroup V) (closed : IsClosed (M : Set V))
    (v : V) (g X : L → V → V) (term : L → ℕ → V → V)
    (D : ℕ → Set L) (depth : J → V → ℕ)
    (A B N n c h k : ℕ) (hn : 1 ≤ n)
    (failure : ∃ j y, y ∈ D N ∧ depth j (X y v) < A * (n+c))
    (growth : ∀ j t, (∃ y ∈ D N, depth j (X y v) ≤ t) →
      ∃ y ∈ D h, depth j (X y v) ≤ B * 2^h * (t+1))
    (fixed : ∀ y ∈ D h, g y v - v ∈ M)
    (series : ∀ y ∈ D h, HasSum (fun i => term y i v) (X y v))
    (integral : ∀ y ∈ D h, ∀ i, g y v - v ∈ M → term y i v ∈ M)
    (coord : ∀ j w, w ∈ M → k ≤ depth j w) :
    k ≤ B * A * (1+c) * 2^h * n := by
  obtain ⟨j, z, hz, bad⟩ := failure
  obtain ⟨y, hy, upper⟩ := growth j (A * (n+c) - 1) ⟨z, hz, by omega⟩
  have lower := coord j _ (log_fixed M closed v (g y) (X y) (term y)
    (series y hy) (integral y hy) (fixed y hy))
  have hc : c ≤ c*n := by simpa using Nat.mul_le_mul_left c hn
  calc
    k ≤ B * 2^h * (A * (n+c) - 1 + 1) := lower.trans upper
    _ ≤ B * 2^h * (A * (n+c)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ B * 2^h * (A * (n+c*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end Q473.LogGrowth2235
