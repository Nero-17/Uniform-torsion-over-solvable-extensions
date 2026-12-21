import Mathlib

namespace Q473Plus.Cad

scoped instance cadPointGroup2970 (W : Type*) [AddCommGroup W] : Group (AddAut W) where
  one := AddEquiv.refl W
  mul := fun g h => h.trans g
  one_mul := by
    intro g
    apply AddEquiv.ext
    intro x
    rfl
  mul_one := by
    intro g
    apply AddEquiv.ext
    intro x
    rfl
  mul_assoc := by
    intro g h k
    apply AddEquiv.ext
    intro x
    rfl
  inv := fun g => g.symm
  inv_mul_cancel := by
    intro g
    apply AddEquiv.ext
    intro x
    exact g.symm_apply_apply x

variable {M : Type*} [AddCommGroup M]

private theorem tateThreeDeep2970 (f : AddAut M)
    (deep : ∀ x, ∃ y, f x - x = (3 : ℕ) • (f y - y))
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y, x = (3 ^ k : ℕ) • y) → x = 0) :
    f = 1 := by
  apply DFunLike.ext
  intro x
  change f x = x
  apply sub_eq_zero.mp
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨f x - x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := deep x
    obtain ⟨z, hz⟩ := ih y
    exact ⟨z, by rw [hy, hz, pow_succ', mul_smul]⟩

private theorem tateThreePow2970 (f : AddAut M)
    (red : ∀ x, ∃ y, f x = x + (3 : ℕ) • y) (n : ℕ) (x : M) :
    (∃ z, (f ^ n) x = x + (3 : ℕ) • z) ∧
    ∃ y, (f ^ n) x - x = n • (f x - x) + (3 : ℕ) • (f y - y) := by
  induction n with
  | zero => exact ⟨⟨0, by rw [pow_zero]; change x = x + (3 : ℕ) • (0 : M); simp⟩,
      ⟨0, by rw [pow_zero]; change x - x = (0 : ℕ) • (f x - x) + (3 : ℕ) • (f 0 - 0); simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨z, hz⟩, y, hy⟩ := ih
    rw [pow_succ']
    change (∃ w, f ((f ^ n) x) = x + (3 : ℕ) • w) ∧
      ∃ w, f ((f ^ n) x) - x = (n+1) • (f x - x) + (3 : ℕ) • (f w - w)
    constructor
    · obtain ⟨w, hw⟩ := red x
      exact ⟨w + f z, by rw [hz, map_add, map_nsmul, hw, smul_add]; abel⟩
    · refine ⟨y + z, ?_⟩
      rw [add_smul, one_smul]
      rw [map_add f y z]
      have he : (3 : ℕ) • z = n • (f x - x) + (3 : ℕ) • (f y - y) := by
        rw [← hy, hz]
        abel
      rw [hz, map_add, map_nsmul]
      calc
        _ = (f x - x) + (3 : ℕ) • (f z - z) + (3 : ℕ) • z := by abel
        _ = _ := by rw [he]; abel

private theorem tateThreeRigidAux2970
    (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y, x = (3 ^ k : ℕ) • y) → x = 0)
    (n : ℕ) (hn : 0 < n) (f : AddAut M) (hf : f ^ n = 1)
    (red : ∀ x, ∃ y, f x = x + (3 : ℕ) • y) : f = 1 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : n % 3 = 0
    · have hcube : (f ^ (n / 3)) ^ 3 = 1 := by
        rw [← pow_mul, show n / 3 * 3 = n by omega, hf]
      have hthird : f ^ (n / 3) = 1 := by
        refine tateThreeDeep2970 _ ?_ sep
        intro x
        let g := f ^ (n / 3)
        obtain ⟨y, hy⟩ := (tateThreePow2970 f red (n / 3) x).1
        obtain ⟨z, hz⟩ := (tateThreePow2970 f red (n / 3) y).1
        change g x = x + (3 : ℕ) • y at hy
        change g y = y + (3 : ℕ) • z at hz
        have he : g (g (g x)) = x := by
          change (g ^ 3) x = x
          exact DFunLike.congr_fun hcube x
        refine ⟨-(y + z), ?_⟩
        change g x - x = (3 : ℕ) • (g (-(y + z)) - -(y + z))
        apply sub_eq_zero.mp
        apply cancel
        calc
          _ = g (g (g x)) - x := by
            simp only [hy, hz, map_add, map_neg, map_nsmul]
            abel
          _ = 0 := sub_eq_zero.mpr he
      exact ih (n / 3) (by omega) (by omega) f hthird red
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, f ^ (3 * q + 1) = 1 := by
        by_cases h1 : n % 3 = 1
        · exact ⟨n / 3, by rw [show 3 * (n / 3) + 1 = n by omega, hf]⟩
        · exact ⟨(n+n) / 3, by rw [show 3 * ((n+n) / 3) + 1 = n+n by omega,
            pow_add, hf, one_mul]⟩
      refine tateThreeDeep2970 _ ?_ sep
      intro x
      obtain ⟨y, hy⟩ := (tateThreePow2970 f red (3*q+1) x).2
      rw [hq] at hy
      change x - x = (3*q+1) • (f x - x) + (3 : ℕ) • (f y - y) at hy
      rw [sub_self, add_smul, one_smul, mul_smul, smul_sub q] at hy
      refine ⟨-(q • x + y), ?_⟩
      rw [map_neg, map_add, map_nsmul]
      calc
        _ = (f x - x) - ((3 : ℕ) • (q • f x - q • x) + (f x - x) + (3 : ℕ) • (f y - y)) := by rw [← hy, sub_zero]
        _ = _ := by abel

theorem tateThreeRigid2970
    (cancel : ∀ x : M, (3 : ℕ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y, x = (3 ^ k : ℕ) • y) → x = 0)
    (f : AddAut M) (hf : IsOfFinOrder f)
    (red : ∀ x, ∃ y, f x - x = (3 : ℕ) • y) : f = 1 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  apply tateThreeRigidAux2970 cancel sep n hn f he
  intro x
  obtain ⟨y, hy⟩ := red x
  exact ⟨y, (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)⟩

end Q473Plus.Cad


