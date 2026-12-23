import Mathlib

namespace Q473.Split1623

variable {K X Y Z A : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup A] [Module K A]

structure Split (K X A : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup A] [Module K A] where
  i : X →ₗ[K] A
  p : A →ₗ[K] X
  pi : ∀ x, p (i x) = x

def block (e : Split K X A) (f : Split K Y A) (u : X →ₗ[K] Y) : A →ₗ[K] A :=
  f.i.comp (u.comp e.p)

def corner (e : Split K X A) (f : Split K Y A) :=
  {t : A →ₗ[K] A // ∀ a, f.i (f.p (t (e.i (e.p a)))) = t a}

def homEquiv (e : Split K X A) (f : Split K Y A) :
    (X →ₗ[K] Y) ≃ corner e f where
  toFun u := ⟨block e f u, by
    intro a
    simp only [block, LinearMap.comp_apply, e.pi, f.pi]⟩
  invFun t := f.p.comp (t.val.comp e.i)
  left_inv u := by
    ext x
    simp only [block, LinearMap.comp_apply, e.pi, f.pi]
  right_inv t := by
    apply Subtype.ext
    ext a
    exact t.property a

theorem block_comp (e : Split K X A) (f : Split K Y A) (h : Split K Z A)
    (u : X →ₗ[K] Y) (v : Y →ₗ[K] Z) :
    (block f h v).comp (block e f u) = block e h (v.comp u) := by
  ext a
  simp only [block, LinearMap.comp_apply, f.pi]

theorem eightfold (dx dy g : ℕ) (hx : dx ≤ g) (hy : dy ≤ g) :
    4 * ((dx + dy) + (dx + dy)) = 8 * (dx + dy) ∧
    8 * (dx + dy) ≤ 16 * g := by omega

end Q473.Split1623
