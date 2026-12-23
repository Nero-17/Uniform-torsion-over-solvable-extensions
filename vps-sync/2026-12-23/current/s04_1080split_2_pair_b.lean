import Mathlib

namespace Q473.X1080.Cartier

/- Work in multiplicative notation with local equations for a common
positive integral multiple of the Q-Cartier divisors. G is the group of
nonzero rational functions. R x is the submonoid regular at x. The
arguments apply even to arbitrary families of equations, hence require
no choice of compatible representatives beyond the given equations. -/
variable {X Y G H : Type*} [CommGroup G] [CommGroup H]

def Effective (R : X → Submonoid G) (D : X → G) : Prop :=
  ∀ x, D x ∈ R x

def QLin (R : X → Submonoid G) (D E : X → G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : G, ∀ x,
    (D x / E x) ^ n / f ∈ R x ∧ ((D x / E x) ^ n / f)⁻¹ ∈ R x

-- Kodaira decomposition at a common denominator.
def Big (R : X → Submonoid G) (ample : (X → G) → Prop) (D : X → G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ A E : X → G, ample A ∧ Effective R E ∧ QLin R (D ^ m) (A * E)

-- Point map and generic pullback of a dominant morphism, with its
-- restriction on regular germs.
structure Dominant (R : X → Submonoid G) (S : Y → Submonoid H) where
  point : Y → X
  generic : G →* H
  regular : ∀ y g, g ∈ R (point y) → generic g ∈ S y

variable {R : X → Submonoid G} {S : Y → Submonoid H}

def pull (π : Dominant R S) (D : X → G) : Y → H :=
  fun y => π.generic (D (π.point y))

theorem pull_effective (π : Dominant R S) {D : X → G} (h : Effective R D) :
    Effective S (pull π D) :=
  fun y => π.regular y _ (h (π.point y))

theorem pull_qlin (π : Dominant R S) {D E : X → G} (h : QLin R D E) :
    QLin S (pull π D) (pull π E) := by
  obtain ⟨n, hn, f, hf⟩ := h
  refine ⟨n, hn, π.generic f, fun y => ?_⟩
  obtain ⟨ha, hb⟩ := hf (π.point y)
  simpa only [pull, map_inv, map_div, map_pow] using
    And.intro (π.regular y _ ha) (π.regular y _ hb)

theorem big_add_effective {ample : (X → G) → Prop} {D F : X → G}
    (hd : Big R ample D) (hf : Effective R F) : Big R ample (D * F) := by
  obtain ⟨m, hm, A, E, ha, he, n, hn, f, h⟩ := hd
  refine ⟨m, hm, A, E * F ^ m, ha, ?_, n, hn, f, ?_⟩
  · intro x
    exact (R x).mul_mem (he x) ((R x).pow_mem (hf x) m)
  · intro x
    have cancel : ((D * F) ^ m) x / (A * (E * F ^ m)) x =
        (D ^ m) x / (A * E) x := by
      simp only [Pi.pow_apply, Pi.mul_apply, mul_pow, ← mul_assoc]
      exact mul_div_mul_right_eq_div _ _ _
    rw [cancel]
    exact h x

theorem big_add_pull {ample : (Y → H) → Prop} (π : Dominant R S)
    {D : Y → H} {E : X → G} (hd : Big S ample D) (he : Effective R E) :
    Big S ample (D * pull π E) :=
  big_add_effective hd (pull_effective π he)

end Q473.X1080.Cartier

