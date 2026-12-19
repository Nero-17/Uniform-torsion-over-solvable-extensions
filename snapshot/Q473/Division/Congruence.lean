import Mathlib

/-! The congruence subgroup acting trivially on the first torsion layer. -/

namespace Q473.Division

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
variable {p n : ℕ}

private theorem powers_fix (g : G) (x : M) (hx : g • x = x) (m : ℕ) :
    g ^ m • x = x := by
  induction m with
  | zero => rw [pow_zero, one_smul]
  | succ m ih => rw [pow_succ', mul_smul, ih, hx]

private theorem powers_translate (g : G) (x y : M) (hx : g • x = x + y)
    (hy : g • y = y) (m : ℕ) : g ^ m • x = x + m • y := by
  induction m with
  | zero => rw [pow_zero, one_smul, zero_smul, add_zero]
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, smul_add, ← smul_comm m g y, hy, hx,
      add_assoc, add_comm y, add_smul, one_smul]

/-- Fixing the first torsion layer gives an explicit exponent at every higher layer. -/
theorem pow_smul_eq_self_of_fixes_p_torsion (g : G)
    (hfix : ∀ x : M, p • x = 0 → g • x = x) (n : ℕ) (x : M)
    (hx : p ^ (n + 1) • x = 0) : g ^ (p ^ n) • x = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_one]
    exact hfix x (by simpa using hx)
  | succ n ih =>
    have hlower : g ^ (p ^ n) • (p • x) = p • x := by
      apply ih
      rw [← mul_smul, ← pow_succ]
      exact hx
    have hdiff : p • (g ^ (p ^ n) • x - x) = 0 := by
      rw [smul_sub, smul_comm p (g ^ (p ^ n)) x, hlower, sub_self]
    have hshift := powers_translate (g ^ (p ^ n)) x (g ^ (p ^ n) • x - x)
      (by abel) (powers_fix g _ (hfix _ hdiff) (p ^ n)) p
    rw [pow_succ p n, pow_mul, hshift, hdiff, add_zero]

/-- The entire group is a p-group when its faithful action fixes the first layer. -/
theorem isPGroup_of_fixes_p_torsion [FaithfulSMul G M]
    (hexp : ∀ x : M, p ^ (n + 1) • x = 0)
    (hfix : ∀ g : G, ∀ x : M, p • x = 0 → g • x = x) : IsPGroup p G := by
  intro g
  refine ⟨n, eq_of_smul_eq_smul (fun x : M => ?_)⟩
  rw [one_smul]
  exact pow_smul_eq_self_of_fixes_p_torsion g (hfix g) n x (hexp x)

/-- The kernel of restriction to the first torsion layer is a p-group. -/
theorem isPGroup_fixingSubgroup_p_torsion (G : Type*) [Group G] [DistribMulAction G M]
    [FaithfulSMul G M] (hexp : ∀ x : M, p ^ (n + 1) • x = 0) :
    IsPGroup p (fixingSubgroup G {x : M | p • x = 0}) := by
  intro g
  refine ⟨n, Subtype.ext ?_⟩
  change (g : G) ^ (p ^ n) = 1
  refine eq_of_smul_eq_smul (fun x : M => ?_)
  rw [one_smul]
  exact pow_smul_eq_self_of_fixes_p_torsion (g : G)
    (fun y hy => g.property ⟨y, hy⟩) n x (hexp x)

/-- In particular the kernel is a p-group on an abelian group of p-power order. -/
theorem isPGroup_fixingSubgroup_of_card (G : Type*) [Group G] [DistribMulAction G M]
    [FaithfulSMul G M] [Finite M] (hcard : Nat.card M = p ^ n) :
    IsPGroup p (fixingSubgroup G {x : M | p • x = 0}) := by
  apply isPGroup_fixingSubgroup_p_torsion G (n := n)
  intro x
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [pow_succ, ← hcard]
  exact dvd_mul_of_dvd_left (addOrderOf_dvd_natCard x) p

end Q473.Division
