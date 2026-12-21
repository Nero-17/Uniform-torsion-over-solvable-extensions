import Q473VolumeLength
import TowerBranches
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_disc_length_drop {K : Type*} [Field K] {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e deg : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (marked : Finset C) (identify : ∀ c, c ∈ marked ↔ (ray c).marked ε)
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
    (factors : F ≃ₗ[K] (∀ c : ↥marked, V c (e c.val)))
    (r : ℕ) (p q : Polynomial ℝ)
    (lower : (p - Polynomial.C (finrank K F : ℝ) * q).degree < (r : WithBot ℕ)) :
    finrank K F = ∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c ∧
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < (r : WithBot ℕ) := by
  have h := volume_marked_push_length (K := K) marked e deg V L degree zero
    residue onto kernel factors
  have eq : marked = discMarked t ((ε * length : ℚ) : ℝ) e := by
    rw [← short_branch_marking t ε length short ray e hl he hf ho]
    ext c
    simp only [identify c, Finset.mem_filter, Finset.mem_univ, true_and]
  have mass : finrank K F = ∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e,
      e c * deg c := by
    rw [← eq]
    exact h
  exact ⟨mass, by rw [← mass]; exact lower⟩

#print axioms volume_disc_length_drop
end Q473Plus.Cad
