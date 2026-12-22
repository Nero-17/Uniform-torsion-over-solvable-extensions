import HilbertParameterCode

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {m : ℕ} (w : HilbertParameterCode U p L m)

theorem encode_of_minor (y : markedPoints p L) (x : Fin m → L)
    (unit : x (w.pivot y) = 1)
    (minor : ∀ i j, w.homogeneous y i * x j = x i * w.homogeneous y j) :
    w.encode y = x := by
  funext i
  have h := minor i (w.pivot y)
  rw [unit, mul_one] at h
  change w.homogeneous y i * (w.homogeneous y (w.pivot y))⁻¹ = x i
  rw [h, mul_assoc, mul_inv_cancel₀ (w.nonzero y), mul_one]

theorem image_of_chart_inverse {test : (Fin m → L) → Prop}
    (inverse : ∀ x, test x → ∃ a : hilbertChartPoints U p L,
      w.decode x = some (a.2.val ≫ U.f a.1 ≫ w.g))
    (minor : ∀ x, test x → ∀ y : markedPoints p L,
      w.decode x = some (y.val ≫ w.g) →
      ∀ i j, w.homogeneous y i * x j = x i * w.homogeneous y j)
    (pivot : ∀ x, test x → ∀ y : markedPoints p L,
      w.decode x = some (y.val ≫ w.g) → x (w.pivot y) = 1) :
    ∀ x, test x → ∃ y, w.encode y = x := by
  intro x hx
  obtain ⟨a, ha⟩ := inverse x hx
  have he : w.decode x = some ((chartImage U p a).val ≫ w.g) := by
    change w.decode x = some ((a.2.val ≫ U.f a.1) ≫ w.g)
    rw [Category.assoc]
    exact ha
  exact ⟨chartImage U p a, w.encode_of_minor _ x (pivot x hx _ he) (minor x hx _ he)⟩

end Q473Plus.Effect.Payload.HilbertParameterCode
