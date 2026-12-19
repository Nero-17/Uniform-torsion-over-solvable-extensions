import Q473.HeightBridge.HyperplaneCoordinateFrame
import Q473.HeightBridge.RegularGerms
import Q473.HeightBridge.HyperplanePresheaf

/-! On a coordinate chart, the twisted rational functions are ordinary
regular functions times the frame to the given power. The submodule
killed on the hyperplane is cut out by the local equation. -/

open AlgebraicGeometry
namespace Q473.Height.HyperplaneGerms

set_option backward.isDefEq.respectTransparency.types false

private theorem change_frame {F : Type} [Field F] (R : Subring F) {a b : F}
    (ha : a ≠ 0) (hab : a / b ∈ R) (hba : b / a ∈ R) (r : F) (d e : ℕ)
    (hr : r / a ^ d * a ^ e ∈ R) : r / b ^ d * b ^ e ∈ R := by
  have h₁ : r / a ^ d * (a / b) ^ d = r / b ^ d := by
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d ha)]
  have h₂ : a ^ e * (b / a) ^ e = b ^ e := by
    rw [div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero e ha)]
  have h := R.mul_mem hr (R.mul_mem (R.pow_mem hab d) (R.pow_mem hba e))
  rwa [mul_mul_mul_comm, h₁, h₂] at h

variable {k D : Type} [Field k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (i : D) [Nonempty (coordinateOpen I i)]

local notation "Y" => Proj (quotientPieces I)

private theorem coordinate_stalk_iff (p : Y) (j : D) (hp : p ∈ coordinateOpen I j)
    (r : (Y).functionField) (d e : ℕ) :
    r / hyperplaneCoordinate I i p ^ d * hyperplaneCoordinate I i p ^ e ∈
      ChartRings.stalkRing Y p ↔
    r / genericRatio I i j ^ d * genericRatio I i j ^ e ∈ ChartRings.stalkRing Y p := by
  have : Nonempty (coordinateOpen I j) := ⟨⟨p, hp⟩⟩
  have hj : genericRatio I i j ≠ 0 := by
    intro h
    have he := genericRatio_mul I i j (Classical.choose (exists_coordinateOpen I p))
    rw [h, zero_mul] at he
    exact hyperplaneCoordinate_ne I i p he.symm
  obtain ⟨left, right⟩ := hyperplaneCoordinate_units I i p j hp
  exact ⟨change_frame _ (hyperplaneCoordinate_ne I i p) right left r d e,
    change_frame _ hj left right r d e⟩

variable [Algebra k (Proj (quotientPieces I)).functionField]
    (constants : ∀ p c, algebraMap k (Proj (quotientPieces I)).functionField c ∈
      ChartRings.stalkRing (Proj (quotientPieces I)) p)
    (d : ℕ) (U : (Proj (quotientPieces I)).Opens) [Nonempty U]
    (j : D) (hU : U ≤ coordinateOpen I j)

include hU

/-- Trivialization of the twist on any nonempty open inside a coordinate chart. -/
theorem regular_iff_coordinate_range (r : (Y).functionField) :
    r ∈ regular k (X := (Y).carrier) (ChartRings.stalkRing Y) constants
      (hyperplaneCoordinate I i) d U ↔
    r / genericRatio I i j ^ d ∈ (algebraMap Γ(Y, U) (Y).functionField).range := by
  rw [ChartRings.mem_range_iff_forall_stalk]
  change (∀ p ∈ U, r / hyperplaneCoordinate I i p ^ d ∈ ChartRings.stalkRing Y p) ↔ _
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  simpa only [pow_zero, mul_one] using coordinate_stalk_iff I i p j (hU hp) r d 0

/-- Divisibility by the local equation is tested in the full section ring. -/
theorem killed_iff_coordinate_range (r : (Y).functionField) :
    r ∈ killed k (X := (Y).carrier) (ChartRings.stalkRing Y) constants
      (hyperplaneCoordinate I i) d U ↔
    r / genericRatio I i j ^ d * genericRatio I i j ∈
      (algebraMap Γ(Y, U) (Y).functionField).range := by
  rw [ChartRings.mem_range_iff_forall_stalk]
  change (∀ p ∈ U, r / hyperplaneCoordinate I i p ^ d * hyperplaneCoordinate I i p ∈
    ChartRings.stalkRing Y p) ↔ _
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  simpa only [pow_one] using coordinate_stalk_iff I i p j (hU hp) r d 1

end Q473.Height.HyperplaneGerms
