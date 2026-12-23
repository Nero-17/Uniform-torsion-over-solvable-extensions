import Mathlib

/- The projective-coordinate presentation of BombieriLangConjecture.lean,
   SchemeSetting, scoped locally to avoid collisions with that file. -/
namespace Q473.CE74.Chart2828
open MvPolynomial
noncomputable section

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime
variable {k : Type} [Field k]

def ofPrime {m : ℕ} (I : Ideal (MvPolynomial (Fin (m + 1)) k)) [I.IsPrime]
    (h : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (r : ∃ b, X b ∉ I) : ProjVariety k where
  M := m
  ideal := I
  homogeneous := h
  relevant := r

namespace ProjVariety
variable (V : ProjVariety k)
abbrev FracField := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)
def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))
def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def chartField (b : Fin (V.M + 1)) : IntermediateField k V.FracField :=
  IntermediateField.adjoin k (Set.range fun i => V.coord i / V.coord b)

theorem chart_eq (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) :
    V.chartField b = V.functionField := by
  have hn : V.coord b ≠ 0 := by
    unfold coord
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (fun h => hb ((Ideal.Quotient.eq_zero_iff_mem).mp h))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨i, b, hb, rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, j, _, rfl⟩
    have hm (a : Fin (V.M + 1)) : V.coord a / V.coord b ∈ V.chartField b :=
      IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
    change V.coord i / V.coord j ∈ V.chartField b
    have hd := (V.chartField b).div_mem (hm i) (hm j)
    rw [div_div_div_cancel_right₀ hn] at hd
    exact hd

/-- Dimension in the function-field convention for integral varieties. -/
def dimension := Algebra.trdeg k V.functionField

theorem chart_trdeg (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) :
    Algebra.trdeg k (V.chartField b) = V.dimension := by
  rw [V.chart_eq b hb]
  rfl

end ProjVariety
end
end Q473.CE74.Chart2828
