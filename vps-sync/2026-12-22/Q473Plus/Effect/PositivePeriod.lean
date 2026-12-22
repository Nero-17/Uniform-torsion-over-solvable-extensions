import Q473Plus.Effect.MarkedBetti
namespace Q473Plus.Effect.RankTables
open Module Q473Plus.Effect.Coleman Q473.Polar
variable {E Γ S : Type} [Ring E] [StarRing E] [AddCommGroup S] [Module ℝ S]
    [FiniteDimensional ℝ S]

def positivePeriod (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (op : E →+* Module.End ℝ S) (B : E) : Prop :=
  star B = B ∧ ∀ x : S, x ≠ 0 → 0 < form (J x) (op B x)

theorem period_pull (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (pos : ∀ x : S, x ≠ 0 → 0 < form (J x) x)
    (op : E →+* Module.End ℝ S)
    (hol : ∀ U x, op U (J x) = J (op U x))
    (adj : ∀ U x y, form (op U x) y = form x (op (star U) y))
    (U : E) (hu : (op U).det ≠ 0) :
    positivePeriod form J op (star U * U) := by
  refine ⟨by simp,?_⟩
  intro x hx
  rw [map_mul,mul_apply_eq_comp,← adj,hol]
  apply pos
  intro h
  apply hx
  apply (LinearMap.equivOfDetNeZero (op U) hu).injective
  change op U x = op U 0
  rw [h,map_zero]

theorem period_divide (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (op : E →+* Module.End ℝ S) (faithful : Function.Injective op)
    (B : E) (n : ℕ) (hn : 0 < n) (h : positivePeriod form J op (n • B)) :
    positivePeriod form J op B := by
  refine ⟨?_,?_⟩
  · have e := congrArg op h.1
    rw [star_nsmul,map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ] at e
    exact faithful (smul_right_injective _ (show (n:ℝ) ≠ 0 by positivity) e)
  · intro x hx
    have p := h.2 x hx
    rw [map_nsmul,LinearMap.smul_apply,map_nsmul,nsmul_eq_mul] at p
    exact pos_of_mul_pos_right p (by positivity)
end Q473Plus.Effect.RankTables
