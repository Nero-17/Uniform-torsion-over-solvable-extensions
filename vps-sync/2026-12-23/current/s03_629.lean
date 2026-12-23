import Mathlib

namespace Q473.CE74.Trace629

variable {A : Type*} [CommRing A]

-- Coordinates on A[ω], ω² = d, and its square.
abbrev Quad (A : Type*) := A × A
abbrev Plane (A : Type*) := Quad A × Quad A

def mul (d : A) (x y : Quad A) : Quad A :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def conjQ (x : Quad A) : Quad A := (x.1, -x.2)
def trQ (x : Quad A) : A := 2 * x.1

def form (d : A) (x y : Plane A) : A :=
  trQ (mul d x.1 y.2 - mul d x.2 y.1)

theorem alternating (d : A) (x : Plane A) : form d x x = 0 := by
  simp [form, trQ, mul]
  <;> ring

def functional (d : A) (x : Plane A) : Plane A →ₗ[A] A where
  toFun := form d x
  map_add' := by intros; simp [form, trQ, mul]; ring
  map_smul' := by intros; simp [form, trQ, mul]; ring

private theorem unitInv {x : A} (h : IsUnit x) : ∃ t, x * t = 1 := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨↑(u⁻¹), u.val_inv⟩

theorem perfect (d : A) (h₂ : IsUnit (2 : A)) (hd : IsUnit d) :
    Function.Bijective (functional d) := by
  obtain ⟨a, ha⟩ := unitInv h₂
  obtain ⟨b, hb⟩ := unitInv (h₂.mul hd)
  let e₁ : Plane A := ((1,0),(0,0))
  let e₂ : Plane A := ((0,1),(0,0))
  let e₃ : Plane A := ((0,0),(1,0))
  let e₄ : Plane A := ((0,0),(0,1))
  let invF := fun f : Plane A →ₗ[A] A =>
    ((a * f e₃, b * f e₄), (-a * f e₁, -b * f e₂))
  have left : Function.LeftInverse invF (functional d) := by
    intro x
    apply Prod.ext <;> apply Prod.ext <;>
      simp [invF, functional, form, trQ, mul, e₁, e₂, e₃, e₄]
    · linear_combination x.1.1 * ha
    · linear_combination x.1.2 * hb
    · linear_combination x.2.1 * ha
    · linear_combination x.2.2 * hb
  refine ⟨left.injective, fun f => ⟨invF f, ?_⟩⟩
  apply LinearMap.ext
  intro y
  have hy : y.1.1 • e₁ + y.1.2 • e₂ + y.2.1 • e₃ + y.2.2 • e₄ = y := by
    apply Prod.ext <;> apply Prod.ext <;> simp [e₁,e₂,e₃,e₄]
  have he := congrArg f hy
  simp only [map_add, map_smul, smul_eq_mul] at he
  rw [← he]
  simp [functional, form, trQ, mul, invF]
  linear_combination (f e₃ * y.2.1 + f e₁ * y.1.1) * ha +
    (f e₄ * y.2.2 + f e₂ * y.1.2) * hb

def order (p : A) (L : ℕ) : Set (Quad A) :=
  {x | ∃ c : A, ∃ z : Quad A, x = (c, 0) + p ^ (2 * L) • z}

theorem mem_order (p : A) (L : ℕ) (x : Quad A) :
    x ∈ order p L ↔ p ^ (2 * L) ∣ x.2 := by
  constructor
  · rintro ⟨c,z,rfl⟩
    exact ⟨z.2, by simp⟩
  · rintro ⟨t,ht⟩
    exact ⟨x.1, (0,t), by apply Prod.ext <;> simp [ht]⟩

def v (p : A) : Quad A := (1, -p)

theorem norm_one (d p : A) (h : IsUnit (1 - d * p ^ 2)) :
    ∃ u : Quad A, mul d u (v p) = conjQ (v p) ∧ mul d u (conjQ u) = (1,0) := by
  obtain ⟨t, ht⟩ := unitInv h
  refine ⟨((1 + d * p ^ 2) * t, 2 * p * t), ?_, ?_⟩
  · apply Prod.ext <;> simp [mul, v, conjQ]
    · linear_combination ht
    · linear_combination p * ht
  · apply Prod.ext <;> simp [mul, conjQ]
    · linear_combination ((1 - d * p ^ 2) * t + 1) * ht
    all_goals ring

end Q473.CE74.Trace629
