import Q473Plus.Lie.WeightIntegral

namespace Q473Plus.Lie
open Matrix

/-- A single coordinate of the original vector computes every eigenvalue
of the comparison subgroup, even when the subgroup is infinite. -/
theorem comparison_weight_coordinate_field {p d : ℕ} [Fact p.Prime]
    (W : Subgroup (Mat d p)ˣ)
    (x : Fin d → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (he : ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat d p).map
      ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    let E := IntermediateField.adjoin ℚ_[p] (Set.range x)
    let j := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
    FiniteDimensional ℚ_[p] E ∧ ∃ i : Fin d, x i ≠ 0 ∧
      ∀ g ∈ W, let y := (g : Mat d p).map j *ᵥ x;
               y i / x i ∈ E ∧ y = (y i / x i) • x ∧
                 ∀ z : AlgebraicClosure ℚ_[p], y = z • x → z ∈ E := by
  let E := IntermediateField.adjoin ℚ_[p] (Set.range x)
  let j := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  refine ⟨IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _), i, hi, ?_⟩
  intro g hg
  let y := (g : Mat d p).map j *ᵥ x
  have hcoord (k : Fin d) : x k ∈ E := IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  have hratio : y i / x i ∈ E := by
    apply E.div_mem _ (hcoord i)
    change (∑ k : Fin d, j ((g : Mat d p) i k) * x k) ∈ E
    apply E.sum_mem
    intro k _
    exact E.mul_mem (E.algebraMap_mem (algebraMap ℤ_[p] ℚ_[p] ((g : Mat d p) i k))) (hcoord k)
  have ratio (z : AlgebraicClosure ℚ_[p]) (hz : y = z • x) : y i / x i = z :=
    (div_eq_iff hi).mpr (congrFun hz i)
  obtain ⟨z, hz⟩ := he g hg
  refine ⟨hratio, ?_, fun a ha => (ratio a ha) ▸ hratio⟩
  change y = (y i / x i) • x
  rw [ratio z hz]
  exact hz

end Q473Plus.Lie
