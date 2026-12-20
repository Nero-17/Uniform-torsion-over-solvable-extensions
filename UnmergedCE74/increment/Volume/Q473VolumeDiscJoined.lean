import Q473VolumeDiscLength
import Q473VolumeDiscSplit
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_disc_clopen_drop {K : Type*} [Field K] {P C : Type} [Group P] [Fintype C]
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
    (res : ∀ c : ↥marked, F →ₗ[K] V c (e c.val))
    (extend : ∀ c : ↥marked, V c (e c.val) →ₗ[K] F)
    (locality : ∀ x : F, (∀ c, res c x = 0) → x = 0)
    (same : ∀ c x, res c (extend c x) = x)
    (disjoint : ∀ c b, c ≠ b → ∀ x, res c (extend b x) = 0)
    (r : ℕ) (p q : Polynomial ℝ)
    (lower : (p - Polynomial.C (finrank K F : ℝ) * q).degree < (r : WithBot ℕ)) :
    finrank K F = (∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c) ∧
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < (r : WithBot ℕ) := by
  exact volume_disc_length_drop (K := K) t ε length short ray e deg hl he hf ho
    marked identify V L degree zero residue onto kernel
    (volume_clopen_factors (V := fun c : ↥marked => V c (e c.val))
      res extend locality same disjoint) r p q lower

#print axioms volume_disc_clopen_drop
end Q473Plus.Cad
