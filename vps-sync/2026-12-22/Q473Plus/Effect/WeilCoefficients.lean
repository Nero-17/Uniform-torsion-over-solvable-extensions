import Q473Plus.Effect.MarkedDivision
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety
variable {K : Type} [Field K] [NumberField K] (F : IntermediateField K (AlgebraicClosure K))
    (X : AbelianVariety K) (N : ℕ)
    (e : ↥(division X.Points N) → ↥(division X.Points N) → AlgebraicClosure K)
    (onto : ∀ ζ : AlgebraicClosure K, ζ^N = 1 → ∃ x y, e x y = ζ)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) x y,
      e (divisionGalois X N σ x) (divisionGalois X N σ y) = (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ) (e x y))
    (fixed : ∀ σ : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K,
      ∀ x : ↥(division X.Points N), restrictLevel F σ • x.val = x.val)

include onto equiv fixed in
theorem weil_roots_fixed (σ : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K)
    (ζ : AlgebraicClosure K) (hζ : ζ^N = 1) : σ ζ = ζ := by
  obtain ⟨x,y,rfl⟩ := onto ζ hζ
  have hx (z : ↥(division X.Points N)) : divisionGalois X N (restrictLevel F σ) z = z :=
    Subtype.ext (fixed σ z)
  exact (equiv (restrictLevel F σ) x y).symm.trans (by rw [hx,hx])

include onto equiv fixed in
theorem weil_roots_mem [IsGalois (rationalField F) (AlgebraicClosure K)]
    (ζ : AlgebraicClosure K) (hζ : ζ^N = 1) : ζ ∈ rationalField F := by
  obtain ⟨z,hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥(rationalField F)) ζ).mpr
    (fun σ => weil_roots_fixed F X N e onto equiv fixed σ ζ hζ)
  rw [← show z.val = ζ from hz]
  exact z.property

include onto equiv fixed in
theorem weil_coefficients [IsGalois (rationalField F) (AlgebraicClosure K)] {R : Type}
    (c : R → AlgebraicClosure K)
    (hc : ∀ r, c r ∈ IntermediateField.adjoin ℚ {ζ : AlgebraicClosure K | ζ^N = 1}) :
    ∀ r, c r ∈ rationalField F := by
  have h : IntermediateField.adjoin ℚ {ζ : AlgebraicClosure K | ζ^N = 1} ≤ F.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun ζ hζ => weil_roots_mem F X N e onto equiv fixed ζ hζ
  exact fun r => h (hc r)
end Q473Plus.Effect.RankTables
