import Mathlib

namespace Cartier473.MarkedRestriction
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- On the open complementary to the unmarked part, its ideal is the unit ideal. -/
theorem restrict_power (I J : Ideal R) (f : R →+* S)
    (away : J.map f = ⊤) (n : ℕ) :
    ((I * J) ^ n).map f = (I.map f) ^ n := by
  rw [Ideal.map_pow, Ideal.map_mul, away, Ideal.mul_top]

def restrictIso (I J : Ideal R) (f : R →+* S)
    (away : J.map f = ⊤) (n : ℕ) :
    ↥(((I * J) ^ n).map f) ≃ₗ[S] ↥((I.map f) ^ n) :=
  LinearEquiv.ofEq _ _ (restrict_power I J f away n)

@[simp] theorem restrictIso_val (I J : Ideal R) (f : R →+* S)
    (away : J.map f = ⊤) (n : ℕ) (x : ↥(((I * J) ^ n).map f)) :
    (restrictIso I J f away n x).val = x.val := rfl

theorem refine_power (I J : Ideal R) (f : R →+* S) (g : S →+* T)
    (away : J.map f = ⊤) (n : ℕ) :
    ((I * J) ^ n).map (g.comp f) = ((I.map f).map g) ^ n := by
  rw [← Ideal.map_map, restrict_power I J f away n, Ideal.map_pow]

theorem overlap (I J : Ideal R) (f : R →+* S) (g : S →+* T)
    (away : J.map f = ⊤) (away' : J.map (g.comp f) = ⊤)
    (n : ℕ) (x : ↥(((I * J) ^ n).map f))
    (y : ↥(((I * J) ^ n).map (g.comp f))) (hy : y.val = g x.val) :
    (restrictIso I J (g.comp f) away' n y).val =
      g (restrictIso I J f away n x).val := by
  simpa only [restrictIso_val] using hy

/-- The kernel on the j-th vanishing layer is exactly the next layer. -/
def layerMap (I : Ideal R) (j : ℕ) :
    ↥(I ^ j) →ₗ[R] R ⧸ (I ^ (j+1)) :=
  (Submodule.mkQ (I ^ (j+1) : Ideal R)).comp (I ^ j : Ideal R).subtype

theorem layer_kernel (I : Ideal R) (j : ℕ) (x : ↥(I ^ j)) :
    layerMap I j x = 0 ↔ x.val ∈ I ^ (j+1) := by
  change Ideal.Quotient.mk (I ^ (j+1)) x.val = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

theorem principal_layer (a b : R) (reg : ∀ x y : R, a*x = a*y → x = y)
    (j : ℕ) :
    a^j * b ∈ Ideal.span ({a^(j+1)} : Set R) ↔ b ∈ Ideal.span ({a} : Set R) := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ]
  have cancel : ∀ x y : R, a^j * x = a^j * y → x = y := by
    induction j with
    | zero => simp
    | succ k ih =>
      intro x y h
      rw [pow_succ, mul_assoc, mul_assoc] at h
      exact reg x y (ih _ _ h)
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, cancel _ _ (hc.trans (mul_assoc _ _ _))⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (mul_assoc _ _ _).symm⟩

end Cartier473.MarkedRestriction
