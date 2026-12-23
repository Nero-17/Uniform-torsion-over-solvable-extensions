import Mathlib

namespace Q473.Dual1127

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

def left : A →+ A × A where
  toFun x := (x, 0)
  map_zero' := rfl
  map_add' := by intro x y; simp

def right : A →+ A × A where
  toFun x := (0, x)
  map_zero' := rfl
  map_add' := by intro x y; simp

def first : A × A →+ A := AddMonoidHom.fst A A
def second : A × A →+ A := AddMonoidHom.snd A A
def total : A × A →+ A := first + second

def dual (f : A × A →+ A) : (A →+ D) →+ (A × A →+ D) where
  toFun χ := χ.comp f
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

def decompose : (A × A →+ D) ≃+ ((A →+ D) × (A →+ D)) where
  toFun χ := (χ.comp left, χ.comp right)
  invFun p := p.1.comp first + p.2.comp second
  left_inv := by
    intro χ
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change χ (x,0) + χ (0,y) = χ (x,y)
    rw [← map_add]
    simp
  right_inv := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro x
      change u x + v 0 = u x
      simp
    · apply AddMonoidHom.ext
      intro y
      change u 0 + v y = v y
      simp
  map_add' := by intros; rfl

def pull (L : A →+ (A →+ D)) (f : A × A →+ A) :
    A × A →+ (A × A →+ D) := (dual f).comp (L.comp f)

theorem graph (L : A →+ (A →+ D)) (q : ℕ) (x y : A) :
    decompose ((pull (q • L) first + pull (q • L) second +
      pull (q • L) total) (x,y)) =
      ((q • L) (2 • x + y), (q • L) (x + 2 • y)) := by
  generalize q • L = T
  apply Prod.ext
  · apply AddMonoidHom.ext
    intro z
    change T x z + T y 0 + T (x+y) (z+0) = T (2 • x + y) z
    simp only [two_nsmul, map_add, AddMonoidHom.add_apply, map_zero, add_zero]
    abel
  · apply AddMonoidHom.ext
    intro z
    change T x 0 + T y z + T (x+y) (0+z) = T (x + 2 • y) z
    simp only [two_nsmul, map_add, AddMonoidHom.add_apply, map_zero, zero_add]
    abel

end Q473.Dual1127
