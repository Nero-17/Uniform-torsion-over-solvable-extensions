import Q473Plus.Effect.RationalField
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K : Type} [Field K] [NumberField K] (F : IntermediateField K (AlgebraicClosure K))

noncomputable def restrictLevel (a : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K :=
  { a.toRingEquiv with
    commutes' := fun k => a.commutes (⟨algebraMap K (AlgebraicClosure K) k,F.algebraMap_mem k⟩ :
      rationalField F) }

theorem restrictLevel_mem (a : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K) :
    restrictLevel F a ∈ F.fixingSubgroup := by
  intro x
  exact a.commutes (⟨x.val,x.property⟩ : rationalField F)

theorem marking_fixed {A : AbelianVariety K} (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (N : ℕ)
    (fixed : ∀ a ∈ F.fixingSubgroup, ∀ x : ↥(division A.Points N),
      (show Field.absoluteGaloisGroup K from a) • x.val = x.val)
    (a : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K)
    {H : Type} [AddCommGroup H]
    (β : H ≃+ ↥(division B.variety.Points N) × ↥(division B.variety.Points N)) (w : H) :
    restrictLevel F a • ((divisionPair P.points N).symm (β w)).val =
      ((divisionPair P.points N).symm (β w)).val :=
  product_fixing P N _ (product_fixing B N _ (fixed _ (restrictLevel_mem F a))) _

theorem rationalField_finite [FiniteDimensional K F] :
    FiniteDimensional ℚ (rationalField F) := by
  apply Module.finite_of_finrank_pos
  rw [rationalField_degree]
  exact Nat.mul_pos (Module.finrank_pos) (Module.finrank_pos)

theorem rationalField_galois [FiniteDimensional K F] :
    IsGalois (rationalField F) (AlgebraicClosure K) := by
  letI := rationalField_finite F
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K _
  letI : Algebra.IsAlgebraic (rationalField F) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := ↥(rationalField F))
  letI : IsAlgClosure (rationalField F) (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  constructor <;> infer_instance
end Q473Plus.Effect.RankTables
