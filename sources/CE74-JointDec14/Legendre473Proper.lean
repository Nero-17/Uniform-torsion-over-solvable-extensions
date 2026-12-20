import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.Legendre473

set_option backward.isDefEq.respectTransparency false in
theorem finite_of_chart_squares {C P : Scheme.{0}} (π : C ⟶ P)
    (U : P.OpenCover) (V : U.I₀ → Scheme.{0})
    (j : ∀ i, V i ⟶ C) (p : ∀ i, V i ⟶ U.X i)
    (sq : ∀ i, IsPullback (j i) (p i) π (U.f i))
    (fin : ∀ i, IsFinite (p i)) : IsFinite π := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) U]
  intro i
  rw [Scheme.Cover.pullbackHom, ← (sq i).isoPullback_inv_snd]
  haveI := fin i
  infer_instance

theorem proper_of_chart_squares {C P S : Scheme.{0}} (π : C ⟶ P)
    (q : P ⟶ S) [IsProper q] (U : P.OpenCover) (V : U.I₀ → Scheme.{0})
    (j : ∀ i, V i ⟶ C) (p : ∀ i, V i ⟶ U.X i)
    (sq : ∀ i, IsPullback (j i) (p i) π (U.f i))
    (fin : ∀ i, IsFinite (p i)) : IsProper (π ≫ q) := by
  haveI := finite_of_chart_squares π U V j p sq fin
  infer_instance

end Q473.Legendre473
