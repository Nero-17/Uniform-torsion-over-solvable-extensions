import Q473Plus.Effect.LineCommonDenominator
import Q473Plus.Effect.DoubleDualLine
import Q473Plus.Effect.LineRank
namespace Q473Plus.Effect.Degree
variable {K ι : Type} [Field K] [Finite ι] (v : ι → K) (A : Subring K) [IsFractionRing A K]

theorem determinant_sections (one : ∃ i, v i = 1) :
    let M := Submodule.span A (Set.range v)
    ∃ (s : ι → Module.Dual A (Module.Dual A M)), (∀ i, s i =
      Module.Dual.eval A M ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩) ∧
      (∀ i, s i = 0 ↔ v i = 0) ∧
      (∀ i j (a b : A), a • s i = b • s j ↔ (a : K) * v i = (b : K) * v j) := by
  let M := Submodule.span A (Set.range v)
  have oneM : (1 : K) ∈ M := Submodule.subset_span one
  have inj := doubleDualLine_injective A M oneM (line_common_denominator A M (line_fg A v))
  let u : ι → M := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨fun i => Module.Dual.eval A M (u i),fun _ => rfl,?_,?_⟩
  · intro i
    change Module.Dual.eval A M (u i) = 0 ↔ _
    rw [← (Module.Dual.eval A M).map_zero, inj.eq_iff]
    exact Subtype.ext_iff
  · intro i j a b
    change a • Module.Dual.eval A M (u i) = b • Module.Dual.eval A M (u j) ↔ _
    rw [← map_smul, ← map_smul, inj.eq_iff]
    exact Subtype.ext_iff
end Q473Plus.Effect.Degree
