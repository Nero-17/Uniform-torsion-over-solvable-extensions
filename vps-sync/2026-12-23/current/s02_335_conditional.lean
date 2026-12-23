import Mathlib

namespace Q473Plus.Log335
open Filter Topology

variable {R L I : Type*} [CommRing R] [AddCommGroup L] [Module R L]

private theorem bound (p v n : ℕ) (hp : 2 ≤ p) (hv : p ^ v ∣ n + 2) :
    v ≤ n + 1 := by
  have h : v + 1 ≤ p ^ v := by
    clear hv
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul ih hp
      omega
  have := Nat.le_of_dvd (by omega : 0 < n + 2) hv
  omega

-- c n is the signed inverse of the prime-to-p part of n+2.
-- The tail starts with the quadratic logarithm term after removing x-1.
def term (p : ℕ) (v : ℕ → ℕ) (c : ℕ → R) (y : Module.End R L) (n : ℕ) :
    Module.End R L :=
  (p : R) ^ (2 * (n + 1) - v n) • (c n • y ^ (n + 1))

theorem images [TopologicalSpace (Module.End R L)]
    (p : ℕ) (hp : 2 ≤ p) (v : ℕ → ℕ) (hv : ∀ n, p ^ v n ∣ n + 2)
    (c : ℕ → R) (x y t : I → Module.End R L)
    (deep : ∀ i, x i - 1 = (p : R) ^ 2 • y i)
    (sum : ∀ i, HasSum (term p v c (y i)) (t i))
    (closed : IsClosed (Set.range (fun a : Module.End R L => (p : R) • a)))
    (localUnit : ∀ a : Module.End R L, IsUnit (1 + (p : R) • a)) :
    (∀ i n, ∃ a : Module.End R L, term p v c (y i) n = (p : R) • a) ∧
    (∀ i, IsUnit (1 + t i) ∧
      LinearMap.range ((x i - 1) * (1 + t i)) = LinearMap.range (x i - 1)) ∧
    (⨆ i, LinearMap.range ((x i - 1) * (1 + t i))) =
      ⨆ i, LinearMap.range ((p : R) ^ 2 • y i) := by
  have div : ∀ i n, ∃ a : Module.End R L, term p v c (y i) n = (p : R) • a := by
    intro i n
    have := bound p (v n) n hp (hv n)
    unfold term
    rw [show 2 * (n + 1) - v n = (2 * (n + 1) - v n - 1) + 1 by omega,
      pow_succ', mul_smul]
    exact ⟨_, rfl⟩
  have each : ∀ i, IsUnit (1 + t i) ∧
      LinearMap.range ((x i - 1) * (1 + t i)) = LinearMap.range (x i - 1) := by
    intro i
    have ht : t i ∈ Set.range (fun a : Module.End R L => (p : R) • a) := by
      apply closed.mem_of_tendsto (sum i)
      apply Eventually.of_forall
      intro s
      choose a ha using div i
      exact ⟨∑ n ∈ s, a n, by simp only [Finset.smul_sum, ha]⟩
    obtain ⟨a, ha⟩ := ht
    change (p : R) • a = t i at ha
    have hu : IsUnit (1 + t i) := ha ▸ localUnit a
    refine ⟨hu, ?_⟩
    obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(u : Module.End R L) b, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨(↑(u⁻¹) : Module.End R L) b, ?_⟩
      change ((x i - 1) * (u : Module.End R L) * (↑(u⁻¹) : Module.End R L)) b = _
      rw [mul_assoc, Units.mul_inv, mul_one]
  exact ⟨div, each, iSup_congr fun i => by rw [(each i).2, deep i]⟩

end Q473Plus.Log335
