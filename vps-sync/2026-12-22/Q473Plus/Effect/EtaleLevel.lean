import Q473Plus.Effect.SplitGroupPoints
import Q473Plus.Effect.DivisionMarking
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Module
open scoped TensorProduct
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety) (N : ℕ)
    (D : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K D]
    {R : Type} [CommRing R] [Algebra (rationalField D) R] [FiniteDimensional (rationalField D) R]
    {H : Type} [AddCommGroup H] [Finite H]
theorem etale_level (ker : D.fixingSubgroup = (divisionRep A N).ker)
    (β : H ≃+ ↥(division B.variety.Points N) × ↥(division B.variety.Points N))
    (Δ : R →ₐ[rationalField D] R ⊗[rationalField D] R)
    (ε : R →ₐ[rationalField D] rationalField D) (neg : R →ₐ[rationalField D] R)
    (x : ↥(division P.variety.Points N) → R →ₐ[rationalField D] AlgebraicClosure K)
    (inj : Function.Injective x)
    (size : finrank (rationalField D) R = Nat.card ↥(division P.variety.Points N))
    (equiv : ∀ (σ : AlgebraicClosure K ≃ₐ[rationalField D] AlgebraicClosure K) i b,
      σ (x i b) = x (divisionGalois P.variety N (restrictLevel D σ) i) b)
    (add : ∀ i j b, pairEval (x i) (x j) (Δ b) = x (i+j) b)
    (unit : ∀ b, algebraMap (rationalField D) (AlgebraicClosure K) (ε b) = x 0 b)
    (inv : ∀ i b, x i (neg b) = x (-i) b) :
    ∃ e : R ≃ₐ[rationalField D] (H → rationalField D),
      (∀ b i, algebraMap (rationalField D) (AlgebraicClosure K) (e b i) =
        x ((divisionPair P.points N).symm (β i)) b) ∧
      (∀ i j b, pairEval (atLabel e i) (atLabel e j) (Δ b) = e b (i+j)) ∧
      (∀ b, ε b = e b 0) ∧ ∀ i b, e (neg b) i = e b (-i) := by
  letI := rationalField_galois D
  let f := β.trans (divisionPair P.points N).symm
  refine split_group_points Δ ε neg (x ∘ f) (inj.comp f.injective)
    (size.trans (Nat.card_congr f.symm.toEquiv)) ?_ ?_ ?_ ?_
  · intro i σ b
    have hf : divisionGalois P.variety N (restrictLevel D σ) (f i) = f i :=
      Subtype.ext ((division_marking_iff B P N β D ker _).mp (restrictLevel_mem D σ) i)
    exact (equiv σ (f i) b).trans (by rw [hf];rfl)
  · intro i j b
    simp only [Function.comp_apply,add,map_add]
  · simpa only [Function.comp_apply,map_zero] using unit
  · intro i b
    simp only [Function.comp_apply,inv,map_neg]
end Q473Plus.Effect.RankTables
