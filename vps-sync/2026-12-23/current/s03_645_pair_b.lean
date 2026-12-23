import Mathlib

namespace Q473Plus.Pair645B

variable {R E : Type*} [CommRing R] [Field E]

theorem separate {V : Type*} (w : E) (hw : 2*w ≠ 0)
    (scale : V → V) (σ : E → E) (hs : σ w = -w)
    (f g : V → Fin 2 → E)
    (hf : ∀ x i, f (scale x) i = w * f x i)
    (hg : ∀ x i, g (scale x) i = σ w * g x i)
    (he : f = g) : f = 0 ∧ g = 0 := by
  subst g
  have h : f = 0 := by
    funext x i
    change f x i = 0
    apply (mul_eq_zero.mp (show 2*w*f x i = 0 by
      have e := (hf x i).symm.trans (hg x i)
      rw [hs] at e
      linear_combination e)).resolve_left hw
  exact ⟨h,h⟩

variable {W : Type*} [AddCommGroup W] [Module R W]

-- Read the (1,1), (1,2), (2,1) entries by evaluation on the two unit vectors.
theorem six (F : (Fin 6 → R) →ₗ[R] W)
    (read : W → Fin 3 → E) (encode : R → R → E)
    (unique : ∀ a b c d, encode a b = encode c d → a = c ∧ b = d)
    (coord : ∀ x, read (F x) =
      ![encode (x 0) (x 1), encode (x 2) (x 3), encode (x 4) (x 5)]) :
    Nonempty (Module.Basis (Fin 6) R (LinearMap.range F)) := by
  have hi : Function.Injective F := by
    intro x y h
    have e := (coord x).symm.trans ((congrArg read h).trans (coord y))
    obtain ⟨a,b⟩ := unique (x 0) (x 1) (y 0) (y 1) (congrFun e 0)
    obtain ⟨c,d⟩ := unique (x 2) (x 3) (y 2) (y 3) (congrFun e 1)
    obtain ⟨f,g⟩ := unique (x 4) (x 5) (y 4) (y 5) (congrFun e 2)
    funext i
    fin_cases i <;> assumption
  exact ⟨(Pi.basisFun R (Fin 6)).map (LinearEquiv.ofInjective F hi)⟩

-- The first diagonal entry carries both H and the scalar pω component.
theorem four (F : (Fin 4 → R) →ₗ[R] W)
    (read : W → Fin 3 → E) (encode : R → R → E)
    (unique : ∀ a b c d, encode a b = encode c d → a = c ∧ b = d)
    (coord : ∀ x, read (F x) =
      ![encode (x 0) (x 3), encode (x 1) 0, encode (x 2) 0]) :
    Nonempty (Module.Basis (Fin 4) R (LinearMap.range F)) := by
  have hi : Function.Injective F := by
    intro x y h
    have e := (coord x).symm.trans ((congrArg read h).trans (coord y))
    obtain ⟨a,d⟩ := unique (x 0) (x 3) (y 0) (y 3) (congrFun e 0)
    have b := (unique (x 1) 0 (y 1) 0 (congrFun e 1)).1
    have c := (unique (x 2) 0 (y 2) 0 (congrFun e 2)).1
    funext i
    fin_cases i <;> assumption
  exact ⟨(Pi.basisFun R (Fin 4)).map (LinearEquiv.ofInjective F hi)⟩

end Q473Plus.Pair645B

namespace Q473Plus.Pair645B
theorem coefficient_unique {R E : Type*} [CommRing R] [Field E]
    (ι : R →+* E) (hi : Function.Injective ι) (u q w : E)
    (hu : u ≠ 0) (hq : q ≠ 0) (hw : 2*w ≠ 0)
    (σ : E →+* E) (hs : σ w = -w) (hfix : ∀ x, σ (ι x) = ι x)
    (hqfix : σ q = q) (a b c d : R)
    (e : u*(ι a + q*ι b*w) = u*(ι c + q*ι d*w)) :
    a = c ∧ b = d := by
  have h := mul_left_cancel₀ hu e
  have k := congrArg σ h
  simp only [map_add, map_mul, hs, hfix, hqfix] at k
  have bd : ι b = ι d := by
    apply mul_left_cancel₀ (mul_ne_zero hw hq)
    linear_combination h - k
  rw [bd] at h
  exact ⟨hi (add_right_cancel h), hi bd⟩
end Q473Plus.Pair645B
