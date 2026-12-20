import Mathlib

noncomputable section
namespace Q473.Legendre473
open MvPolynomial

def equation (b : Bool) : MvPolynomial (Fin 2) ℚ :=
  if b then X 1 ^ 2 - X 0 * (1 - X 0) * (1 - 3 * X 0)
  else X 1 ^ 2 - X 0 * (X 0 - 1) * (X 0 - 3)

abbrev Chart (b : Bool) := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {equation b}

def chartQuot (b : Bool) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Chart b :=
  Ideal.Quotient.mkₐ ℚ _

def x (b : Bool) : Chart b := chartQuot b (X 0)
def y (b : Bool) : Chart b := chartQuot b (X 1)

abbrev Overlap (b : Bool) := Localization.Away (x b)
def ox (b : Bool) : Overlap b := algebraMap (Chart b) (Overlap b) (x b)
def oy (b : Bool) : Overlap b := algebraMap (Chart b) (Overlap b) (y b)
def invX (b : Bool) : Overlap b := IsLocalization.Away.invSelf (x b)

theorem ox_invX (b : Bool) : ox b * invX b = 1 := by
  exact IsLocalization.Away.mul_invSelf (S := Overlap b) (x b)

theorem chart_ext {b : Bool} {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : Chart b →ₐ[ℚ] R} (hx : f (x b) = g (x b)) (hy : f (y b) = g (y b)) :
    f = g := by
  have h : f.comp (chartQuot b) = g.comp (chartQuot b) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact hx
    · exact hy
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun h p

theorem chart_equation (b : Bool) : chartQuot b (equation b) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end Q473.Legendre473


