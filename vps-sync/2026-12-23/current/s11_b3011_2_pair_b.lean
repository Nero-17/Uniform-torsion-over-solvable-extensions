import Mathlib

namespace Q473.Primary3011

variable {P : Type*} [Fintype P]

theorem primary_preserved {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p : ℕ) (x : A) (hx : ∃ k : ℕ, p ^ k • x = 0) :
    ∃ k : ℕ, p ^ k • f x = 0 := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- Apply to any two levels. The summation formulas characterize the
primary decompositions, and the square for each summand is inclusion. -/
theorem primary_natural {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {M N : P → Type*} [∀ p, AddCommGroup (M p)] [∀ p, AddCommGroup (N p)]
    (a : A ≃+ (∀ p, M p)) (b : B ≃+ (∀ p, N p))
    (i : ∀ p, M p →+ A) (j : ∀ p, N p →+ B)
    (sa : ∀ x, a.symm x = ∑ p, i p (x p))
    (sb : ∀ x, b.symm x = ∑ p, j p (x p))
    (f : A →+ B) (g : ∀ p, M p →+ N p)
    (comm : ∀ p y, f (i p y) = j p (g p y)) (x : A) :
    b (f x) = fun p => g p (a x p) := by
  apply b.symm.injective
  rw [AddEquiv.symm_apply_apply, sb]
  calc
    f x = f (a.symm (a x)) := by rw [AddEquiv.symm_apply_apply]
    _ = _ := by
      rw [sa, map_sum]
      exact Finset.sum_congr rfl (fun p _ => comm p _)

def productIso {M N : P → Type*} [∀ p, AddCommGroup (M p)]
    [∀ p, AddCommGroup (N p)] (e : ∀ p, M p ≃+ N p) :
    (∀ p, M p) ≃+ (∀ p, N p) where
  toFun x p := e p (x p)
  invFun y p := (e p).symm (y p)
  left_inv x := funext fun p => (e p).symm_apply_apply (x p)
  right_inv y := funext fun p => (e p).apply_symm_apply (y p)
  map_add' x y := funext fun p => map_add (e p) (x p) (y p)

theorem preserve_all_levels {M N : P → Type*} [∀ p, AddCommGroup (M p)]
    [∀ p, AddCommGroup (N p)] (e : ∀ p, M p ≃+ N p)
    (L : ∀ p, ℕ → AddSubgroup (M p)) (T : ∀ p, ℕ → AddSubgroup (N p))
    (h : ∀ p n x, e p x ∈ T p n ↔ x ∈ L p n) :
    ∃ E : (∀ p, M p) ≃+ (∀ p, N p),
      ∀ n x, (∀ p, E x p ∈ T p n) ↔ (∀ p, x p ∈ L p n) := by
  refine ⟨productIso e, fun n x => ?_⟩
  exact forall_congr' fun p => h p n (x p)

theorem finite_tables (T : P → Type*) [∀ p, Finite (T p)]
    {X : Type*} (assemble : (∀ p, T p) → X) :
    (Set.range assemble).Finite := Set.finite_range assemble

end Q473.Primary3011