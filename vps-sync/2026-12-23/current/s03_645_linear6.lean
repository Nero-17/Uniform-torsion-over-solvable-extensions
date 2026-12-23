import Mathlib

namespace Q473.LinearSix

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]
variable (p : R) (u ω : E) (N L : ℕ)

def entry (a b : R) : E :=
  u ^ N * (algebraMap R E a + algebraMap R E p ^ (2 * L) * algebraMap R E b * ω)

def act (c : Fin 6 → R) (x : E × E) : E × E :=
  let A := entry p u ω N L (c 0) (c 1)
  let B := entry p u ω N L (c 2) (c 3)
  let C := entry p u ω N L (c 4) (c 5)
  (A * x.1 + B * x.2, C * x.1 - A * x.2)

theorem columns (c : Fin 6 → R) :
    act p u ω N L c (1, 0) =
      (entry p u ω N L (c 0) (c 1), entry p u ω N L (c 4) (c 5)) ∧
    act p u ω N L c (0, 1) =
      (entry p u ω N L (c 2) (c 3), -entry p u ω N L (c 0) (c 1)) := by
  simp [act]

theorem commutes (c : Fin 6 → R) (x : E × E) :
    act p u ω N L c (ω • x) = ω • act p u ω N L c x := by
  apply Prod.ext <;> simp [act] <;> ring

def linearSix : (Fin 6 → R) →ₗ[R] (E × E → E × E) where
  toFun := act p u ω N L
  map_add' := by
    intro c d
    funext x
    apply Prod.ext <;> simp [act, entry] <;> ring
  map_smul' := by
    intro r c
    funext x
    apply Prod.ext <;> simp [act, entry, Algebra.smul_def] <;> ring

theorem recover
    (hi : Function.Injective (algebraMap R E))
    (σ : E ≃+* E) (fixes : ∀ a : R, σ (algebraMap R E a) = algebraMap R E a)
    (hw : σ ω = -ω) (h2 : 2 * ω ≠ 0)
    (hp : algebraMap R E p ≠ 0) (hu : u ≠ 0)
    {a b c d : R} (h : entry p u ω N L a b = entry p u ω N L c d) :
    a = c ∧ b = d := by
  unfold entry at h
  have e := mul_left_cancel₀ (pow_ne_zero N hu) h
  have f := congrArg σ e
  simp only [map_add, map_mul, map_pow, fixes, hw] at f
  have bd : b = d := by
    apply hi
    apply mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero (2 * L) hp))
    linear_combination e - f
  subst d
  exact ⟨hi (add_right_cancel e), rfl⟩

theorem injective
    (hi : Function.Injective (algebraMap R E))
    (σ : E ≃+* E) (fixes : ∀ a : R, σ (algebraMap R E a) = algebraMap R E a)
    (hw : σ ω = -ω) (h2 : 2 * ω ≠ 0)
    (hp : algebraMap R E p ≠ 0) (hu : u ≠ 0) :
    Function.Injective (linearSix p u ω N L) := by
  intro c d h
  change act p u ω N L c = act p u ω N L d at h
  have e := congrFun h (1, 0)
  have f := congrFun h (0, 1)
  rw [(columns p u ω N L c).1, (columns p u ω N L d).1] at e
  rw [(columns p u ω N L c).2, (columns p u ω N L d).2] at f
  obtain ⟨h0, h1⟩ := recover p u ω N L hi σ fixes hw h2 hp hu (congrArg Prod.fst e)
  obtain ⟨h2', h3⟩ := recover p u ω N L hi σ fixes hw h2 hp hu (congrArg Prod.fst f)
  obtain ⟨h4, h5⟩ := recover p u ω N L hi σ fixes hw h2 hp hu (congrArg Prod.snd e)
  funext i
  fin_cases i <;> assumption

end Q473.LinearSix
