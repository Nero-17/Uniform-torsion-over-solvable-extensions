import Mathlib

namespace Q473.Orbit2988

variable {Γ F T L : Type*} [Group Γ] [Group F] [Field L]
  [MulAction Γ L] [MulAction Γ T] [MulAction F T]

abbrev scalar (Γ T L : Type*) [Group Γ] [MulAction Γ T] [MulAction Γ L] :=
  {c : T → L // ∀ (g : Γ) (t : T), c (g • t) = g • c t}

abbrev regular (Γ F T L : Type*) [Group Γ] [Group F]
    [MulAction Γ T] [MulAction F T] [MulAction Γ L] :=
  {f : T → F → L //
    (∀ (g : Γ) (t : T) (a : F), f (g • t) a = g • f t a) ∧
    (∀ (b : F) (t : T) (a : F), f (b • t) a = f t (b⁻¹ * a))}

/-- No ordering of the markings is needed. -/
def orbitEquiv (comm : ∀ (a : F) (g : Γ) (t : T), a • (g • t) = g • (a • t)) :
    scalar Γ T L ≃ regular Γ F T L where
  toFun c := ⟨fun t a => c.val (a⁻¹ • t), by
    constructor
    · intro g t a
      change c.val (a⁻¹ • (g • t)) = g • c.val (a⁻¹ • t)
      rw [comm, c.property]
    · intro b t a
      change c.val (a⁻¹ • (b • t)) = c.val ((b⁻¹ * a)⁻¹ • t)
      rw [mul_inv_rev, inv_inv, mul_smul]⟩
  invFun f := ⟨fun t => f.val t 1, fun g t => f.property.1 g t 1⟩
  left_inv c := by
    apply Subtype.ext
    funext t
    change c.val ((1 : F)⁻¹ • t) = c.val t
    rw [inv_one, one_smul]
  right_inv f := by
    apply Subtype.ext
    funext t a
    change f.val (a⁻¹ • t) 1 = f.val t a
    rw [f.property.2, inv_inv, mul_one]

/-- The torsor axiom gives uniqueness of the translating marking.
Evaluating a stabilizing translation at the identity detects it. -/
theorem trivial_stabilizer
    (comm : ∀ (a : F) (g : Γ) (t : T), a • (g • t) = g • (a • t))
    (torsor : ∀ x y : T, ∃! a : F, a • x = y)
    (c : scalar Γ T L) (hc : Function.Injective c.val)
    (t : T) (b : F)
    (h : ∀ a : F, (orbitEquiv comm c).val t (b⁻¹ * a) =
      (orbitEquiv comm c).val t a) : b = 1 := by
  have he := h 1
  change c.val ((b⁻¹ * 1)⁻¹ • t) = c.val ((1 : F)⁻¹ • t) at he
  rw [mul_one, inv_inv, inv_one, one_smul] at he
  exact (torsor t t).unique (hc he) (one_smul F t)

end Q473.Orbit2988
