import Mathlib
namespace Q473.CE74.Generic2856
open MvPolynomial
structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

theorem coord_eval_zero_iff (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coord P = 0 ↔ P ∈ V.ideal := by
  let R := MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal
  let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField :=
    (IsScalarTower.toAlgHom k R V.FracField).comp (Ideal.Quotient.mkₐ k V.ideal)
  have h : aeval V.coord = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [h]
  change algebraMap R V.FracField (Ideal.Quotient.mk V.ideal P) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective R V.FracField)]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem coord_ne_zero : V.coord ≠ 0 := by
  obtain ⟨i, hi⟩ := V.relevant
  intro h
  apply hi
  apply (V.coord_eval_zero_iff (X i)).mp
  rw [aeval_X, h]
  rfl

theorem generic_point : V.IsPoint V.coord :=
  ⟨V.coord_ne_zero, fun P hP => (V.coord_eval_zero_iff P).mpr hP⟩

theorem generic_kernel : RingHom.ker (aeval V.coord) = V.ideal := by
  ext P
  exact V.coord_eval_zero_iff P

end ProjVariety
end Q473.CE74.Generic2856
