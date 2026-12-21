import HilbertLineRepresentative
import ChartTransition

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)} {m : ℕ}
    (w : HilbertParameterCode U p L m)

/-- The coefficients are fixed before choosing the marked point or chart. -/
noncomputable def familyLinear (a : Fin m → L) (y : markedPoints p L) (i : Fin m) : L :=
  ∑ j, a j * (w.homogeneous y j / w.homogeneous y i)

theorem familyLinear_overlap (a : Fin m → L) (y : markedPoints p L)
    (i k : Fin m) (hi : w.homogeneous y i ≠ 0) (hk : w.homogeneous y k ≠ 0) :
    w.familyLinear a y i =
      (w.homogeneous y k / w.homogeneous y i) * w.familyLinear a y k ∧
    Ideal.span ({w.familyLinear a y i} : Set L) =
      Ideal.span ({w.familyLinear a y k} : Set L) := by
  let x : Fin m → L := fun j => w.homogeneous y j / w.homogeneous y i
  let z : Fin m → L := fun j => w.homogeneous y j / w.homogeneous y k
  have h : ∀ j, x j = x k * z j := by
    intro j
    dsimp [x, z]
    field_simp
  exact ⟨Cartier473.chart_linear_transition a x z k h,
    Cartier473.chart_linear_span a x z i k (div_self hi) h⟩

theorem familyLinear_pivot (a : Fin m → L) (y : markedPoints p L)
    (i : Fin m) (hi : w.homogeneous y i ≠ 0) :
    w.familyLinear a y i = 0 ↔ w.familyLinear a y (w.pivot y) = 0 := by
  rw [(w.familyLinear_overlap a y i (w.pivot y) hi (w.nonzero y)).1,
    mul_eq_zero, or_iff_right (div_ne_zero (w.nonzero y) hi)]

end Q473Plus.Effect.Payload.HilbertParameterCode
