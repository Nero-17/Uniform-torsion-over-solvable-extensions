import Q473Plus.Effect.EtaleLevel
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
theorem bounded_mark_coordinates (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (N : ℕ) (hn : 0 < N)
    (D : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K D]
    (ker : D.fixingSubgroup = (divisionRep A N).ker)
    (deg : Module.finrank K D = Nat.card (divisionRep A N).range)
    (rep : (divisionRep A N).range → Fin (2*A.dim) → Fin (2*A.dim) → ZMod N)
    (inj : Function.Injective rep) :
    Module.finrank ℚ (rationalField D) ≤
      Module.finrank ℚ K * Nat.card (Fin (2*A.dim) → Fin (2*A.dim) → ZMod N) ∧
    ∀ (I : Type) (x : ↥(division P.variety.Points N) → I → AlgebraicClosure K),
      (∀ (σ : AlgebraicClosure K ≃ₐ[rationalField D] AlgebraicClosure K) t i,
        σ (x t i) = x (divisionGalois P.variety N (restrictLevel D σ) t) i) →
      ∃! y : ↥(division P.variety.Points N) → I → ↥(rationalField D),
        ∀ t i, algebraMap (rationalField D) (AlgebraicClosure K) (y t i) = x t i := by
  let : NeZero N := ⟨hn.ne'⟩
  constructor
  · rw [rationalField_degree,deg]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective rep inj)
  intro I x equiv
  let := rationalField_galois D
  have h : ∀ t i, ∃ z : ↥(rationalField D),
      algebraMap (rationalField D) (AlgebraicClosure K) z = x t i := by
    intro t i
    refine IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (x t i)).mpr ?_)
    intro σ
    have a := restrictLevel_mem D σ
    rw [ker] at a
    have fixed := (divisionRep_ker A N (restrictLevel D σ)).mp a
    have e : divisionGalois P.variety N (restrictLevel D σ) t = t :=
      Subtype.ext (product_fixing P N _ (product_fixing B N _ fixed) t)
    exact (equiv σ t i).trans (by rw [e])
  choose y hy using h
  refine ⟨y,hy,?_⟩
  intro z hz
  funext t i
  exact (algebraMap (rationalField D) (AlgebraicClosure K)).injective
    ((hz t i).trans (hy t i).symm)
end Q473Plus.Effect.RankTables
#print axioms Q473Plus.Effect.RankTables.bounded_mark_coordinates
