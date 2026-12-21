import Q473VolumeDiscLength
import Q473VolumeLength
import TowerBranches
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_branch_zero_drop {K : Type*} [Field K] {P C : Type} [Group P] [Fintype C]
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
    (factors : F ≃ₗ[K] (∀ c : ↥marked, V c (e c.val)))
    (p q : Polynomial ℝ) (point : ℝ)
    (hp : p.natDegree ≤ 0) (hq : q.natDegree ≤ 0)
    (sections : p.eval point = (finrank K F : ℝ) * q.eval point) :
    finrank K F = ∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c ∧
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < ((0 : ℕ) : WithBot ℕ) := by
  have constant (a : Polynomial ℝ) (ha : a.natDegree ≤ 0) :
      a = Polynomial.C (a.eval point) := by
    have eq : a = Polynomial.C (a.coeff 0) := by
      ext i
      cases i with
      | zero => simp
      | succ i =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (Nat.succ_pos i))]
        simp
    conv => rhs; rw [eq, Polynomial.eval_C]
    exact eq
  refine volume_disc_length_drop (K := K) t ε length short ray e deg hl he hf ho
    marked identify V L degree zero residue onto kernel factors 0 p q ?_
  have eq : p = Polynomial.C (finrank K F : ℝ) * q := by
    calc
      p = Polynomial.C (p.eval point) := constant p hp
      _ = Polynomial.C (finrank K F : ℝ) * Polynomial.C (q.eval point) := by
        rw [sections, map_mul]
      _ = _ := congrArg (fun a => Polynomial.C (finrank K F : ℝ) * a) (constant q hq).symm
  rw [eq, sub_self]
  simp

#print axioms volume_branch_zero_drop
end Q473Plus.Cad
