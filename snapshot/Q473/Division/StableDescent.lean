import Q473.Division.FieldSaturation
import Q473.Division.ClosedSubgroup
import Q473.Division.FixedDimension

/-! Galois descent of the geometric image over the field fixed by H.
    The source and its parametrisation remain over the algebraic closure. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

theorem stableCMImageModel_of_closedSubgroup (A : AbelianVariety K)
    (comparison : ∀ (L : Type) [Field L] [NumberField L],
      (∀ X : AbelianVariety L, AnalyticUniformisation X) ∧
      ∀ X : AbelianVariety (AlgebraicClosure L), AnalyticUniformisation X)
    (split : PoincareSplitting A) (subgroup : ClosedSubgroupVariety A) :
    StableCMImageModel A := by
  intro H hc hfinite B f hB hrep hf hs
  let : NumberField (fixedField H) := NumberField.of_module_finite K (fixedField H)
  obtain ⟨u, hu, hpt⟩ := exists_field_factor (B := B) (A := A) (f := f)
    (fixedField H) hrep
  obtain ⟨hz, hconn⟩ := field_image_closed_connected (B := B) (u := u) hu
  have he := field_saturation (B := B) (A := A) (f := f) (u := u) hc hs hpt
  obtain ⟨Y, j, k, hj, hbase, him, hk⟩ := subgroup (fixedField H) hfinite
    (Set.range u) hz hconn ⟨f.range, he⟩
  obtain ⟨i, hi, hsurj, hki, htriangle⟩ :=
    represented_factor_of_closed (A := A) (B := B) (Y := Y) (k := k)
      (f := f) (u := u) (j := j) hu hpt hbase him hk he
  obtain ⟨n, r, hn, hr, _⟩ := split.retract B f hB hrep hf
  have hri (x) : (r.comp k) (i x) = n • x := by
    rw [AddMonoidHom.comp_apply, hki, hr]
  obtain ⟨hdim, hker⟩ := split_dimension_kernel (F := fixedField H) (B := B) (Y := Y)
    ((comparison K).2 B) ((comparison (fixedField H)).1 Y) i (r.comp k) n hn hri hsurj
  exact ⟨Y, i, j, hdim, hi, hsurj, hker, hj, hbase, htriangle⟩

end Q473.Division

