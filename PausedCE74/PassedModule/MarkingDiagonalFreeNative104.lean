import MarkingFreeNative91
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


abbrev MarkingPair104 (V W E : Type) [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] :=
  (V ≃ₗ[ZMod 3] W) × ↥(regularFree91 (V ≃ₗ[ZMod 3] V) E)

def diagonal104 {E : Type} (z : MarkingPair104 V W E) (u : V ≃ₗ[ZMod 3] V) :
    MarkingPair104 V W E := (markingRight90 z.1 u,shiftFree91 z.2 u)

theorem diagonal_laws104 {E : Type} (z : MarkingPair104 V W E) (u t : V ≃ₗ[ZMod 3] V) :
    diagonal104 z 1 = z ∧ diagonal104 (diagonal104 z u) t = diagonal104 z (u*t) ∧
    (diagonal104 z u = diagonal104 z t → u = t) := by
  refine ⟨Prod.ext (marking_right_laws90 z.1 u t).1 (Subtype.ext ?_),
    Prod.ext (marking_right_laws90 z.1 u t).2 (Subtype.ext ?_),?_⟩
  · funext x
    change z.2.val (1*x) = z.2.val x
    rw [one_mul]
  · funext x
    change z.2.val (u*(t*x)) = z.2.val (u*t*x)
    rw [mul_assoc]
  · intro he
    have h := congrArg (markingCoordinates90 z.1) (congrArg Prod.fst he)
    change markingCoordinates90 z.1 (markingRight90 z.1 u) =
      markingCoordinates90 z.1 (markingRight90 z.1 t) at h
    rw [marking_right_coordinates90,marking_right_coordinates90] at h
    exact mul_left_cancel h

#print axioms diagonal_laws104
end Q473Plus.Lie.Grid.Model
