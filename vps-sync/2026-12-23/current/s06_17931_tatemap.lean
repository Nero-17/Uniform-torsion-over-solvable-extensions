import Mathlib

namespace Q473Plus.Tate17931

variable (ℓ : ℕ) (X : Type*) [AddCommGroup X]

def compatible : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ j : ℕ, ℓ • x (j+1) = x j}
  zero_mem' := ⟨rfl, fun _ => smul_zero ℓ⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · change x 0 + y 0 = 0
      rw [hx.1, hy.1, add_zero]
    · intro j
      change ℓ • (x (j+1) + y (j+1)) = x j + y j
      rw [smul_add, hx.2 j, hy.2 j]
  neg_mem' := by
    intro x hx
    constructor
    · change -x 0 = 0
      rw [hx.1, neg_zero]
    · intro j
      change ℓ • (-x (j+1)) = -x j
      rw [smul_neg, hx.2 j]

variable {X} {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]

def project (j : ℕ) : ↥(compatible ℓ X) →+ X where
  toFun x := x.val j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsion (x : ↥(compatible ℓ X)) (j : ℕ) :
    (ℓ ^ j) • project ℓ j x = 0 := by
  change (ℓ ^ j) • x.val j = 0
  induction j with
  | zero => rw [pow_zero, one_smul, x.property.1]
  | succ j ih => rw [pow_succ, mul_smul, x.property.2 j, ih]

def T (u : X →+ Y) : ↥(compatible ℓ X) →+ ↥(compatible ℓ Y) where
  toFun x := ⟨fun j => u (x.val j), by
    constructor
    · change u (x.val 0) = 0
      rw [x.property.1, map_zero]
    · intro j
      change ℓ • u (x.val (j+1)) = u (x.val j)
      rw [← map_nsmul, x.property.2 j]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero u)
  map_add' x y := Subtype.ext (funext fun j => map_add u (x.val j) (y.val j))

theorem naturality (u : X →+ Y) (j : ℕ) :
    (project ℓ j).comp (T ℓ u) = u.comp (project ℓ j) := by
  apply AddMonoidHom.ext
  intro x
  rfl

theorem composition (u : X →+ Y) (v : Y →+ Z) :
    T ℓ (v.comp u) = (T ℓ v).comp (T ℓ u) := by
  apply AddMonoidHom.ext
  intro x
  rfl

def multiplication (n : ℕ) : X →+ X where
  toFun x := (ℓ ^ n) • x
  map_zero' := smul_zero (ℓ ^ n)
  map_add' _ _ := smul_add _ _ _

theorem on_multiplication (n : ℕ) :
    T ℓ (multiplication ℓ n : X →+ X) = multiplication ℓ n := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext j
  exact (map_nsmul (project ℓ j) (ℓ ^ n) x).symm

theorem both_composites (n : ℕ) (q : X →+ Y) (q' : Y →+ X)
    (h : q'.comp q = multiplication ℓ n) (h' : q.comp q' = multiplication ℓ n) :
    (T ℓ q').comp (T ℓ q) = multiplication ℓ n ∧
    (T ℓ q).comp (T ℓ q') = multiplication ℓ n := by
  constructor
  · rw [← composition, h, on_multiplication]
  · rw [← composition, h', on_multiplication]

end Q473Plus.Tate17931
