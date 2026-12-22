import Q473Plus.Effect.MarkingFixed
import Q473Plus.Effect.DivisionField
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
theorem factor_fixing (B : BinaryProduct A A) (N : ℕ) (a : Field.absoluteGaloisGroup K)
    (fix : ∀ x : ↥(division B.variety.Points N), a • x.val = x.val)
    (x : ↥(division A.Points N)) : a • x.val = x.val := by
  have h := (divisionPair_galois A N B a (x,0)).trans
    (fix ((divisionPair B.points N).symm (x,0)))
  have e := (divisionPair B.points N).symm.injective (Subtype.ext h)
  exact congrArg (fun y => y.1.val) e

theorem division_marking_iff (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (N : ℕ)
    {H : Type} [AddCommGroup H]
    (β : H ≃+ ↥(division B.variety.Points N) × ↥(division B.variety.Points N))
    (E : IntermediateField K (AlgebraicClosure K))
    (ker : E.fixingSubgroup = (divisionRep A N).ker)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    σ ∈ E.fixingSubgroup ↔ ∀ w, (show Field.absoluteGaloisGroup K from σ) •
      ((divisionPair P.points N).symm (β w)).val = ((divisionPair P.points N).symm (β w)).val := by
  rw [ker,divisionRep_ker]
  constructor
  · exact fun h w => product_fixing P N _ (product_fixing B N _ h) _
  · intro h
    apply factor_fixing B N
    apply factor_fixing P N
    intro z
    obtain ⟨w,rfl⟩ := (β.trans (divisionPair P.points N).symm).surjective z
    exact h w
end Q473Plus.Effect.RankTables
