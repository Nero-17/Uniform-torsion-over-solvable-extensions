import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertChartGluedScale473 {n : ℕ} (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (himg : hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w)
    (v : markedPoints p L → Fin n → L) (a : L) (x : Fin n → L)
    (hv : v (hilbertLocalMarkedImage473 U p i z) ≠ 0)
    (ha : x = a • v (hilbertLocalMarkedImage473 U p i z)) :
    x = a • v (hilbertLocalMarkedImage473 U p j w) ∧
      ∀ b : L, x = b • v (hilbertLocalMarkedImage473 U p j w) → a = b := by
  rw [← himg]
  refine ⟨ha, ?_⟩
  intro b hb
  obtain ⟨k, hk⟩ : ∃ k, v (hilbertLocalMarkedImage473 U p i z) k ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have hcoord := congrFun (ha.symm.trans hb) k
  change a * v (hilbertLocalMarkedImage473 U p i z) k =
    b * v (hilbertLocalMarkedImage473 U p i z) k at hcoord
  exact mul_right_cancel₀ hk hcoord

end Q473Plus.Effect.Payload
