import Q473Plus.Effect.PolarBetti
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K : Type} [Field K] [NumberField K]
noncomputable def rationalField (F : IntermediateField K (AlgebraicClosure K)) :
    IntermediateField (IntermediateField.adjoin ℚ (∅ : Set (AlgebraicClosure K))) (AlgebraicClosure K) :=
  IntermediateField.extendScalars
    (show IntermediateField.adjoin ℚ (∅ : Set (AlgebraicClosure K)) ≤ F.restrictScalars ℚ by
      rw [IntermediateField.adjoin_empty]; exact bot_le)

theorem rationalField_degree (F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K F] :
    Module.finrank ℚ (rationalField F) = Module.finrank ℚ K * Module.finrank K F := by
  rw [Module.finrank_mul_finrank]
  let e : ↥(rationalField F) ≃ₗ[ℚ] ↥F :=
    { toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.val,x.property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        apply Subtype.ext
        change ((r • x : ↥(rationalField F)).val) = r • x.val
        rfl }
  exact e.finrank_eq

theorem product_fixing {A : AbelianVariety K} (B : BinaryProduct A A)
    (N : ℕ) (a : Field.absoluteGaloisGroup K)
    (fix : ∀ x : ↥(division A.Points N), a • x.val = x.val)
    (x : ↥(division B.variety.Points N)) : a • x.val = x.val := by
  let t := divisionPair B.points N
  obtain ⟨y,rfl⟩ := t.symm.surjective x
  have h : divisionGalois A N a = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro z
    exact Subtype.ext (fix z)
  have e := divisionPair_galois A N B a y
  rw [h] at e
  exact e.symm
end Q473Plus.Effect.RankTables
