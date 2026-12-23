import Q473Plus.Effect.DivisionField
import Q473Plus.Effect.RationalField

namespace Q473.CE74.Tower2340
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge
open Q473Plus.Effect.RankTables

/-- The field cut out by the action on A[ℓ²], with the absolute degree
bound of line 2341. The matrix size is twice the dimension of this A. -/
theorem divisionTwo {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (ℓ d : ℕ) [Fact ℓ.Prime]
    (hd : Module.finrank ℚ K ≤ d) (analytic : GeometricUniformisation) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      F.fixingSubgroup = (divisionRep A (ℓ^2)).ker ∧
      (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        σ ∈ F.fixingSubgroup ↔ ∀ x : ↥(division A.Points (ℓ^2)),
          (show Field.absoluteGaloisGroup K from σ) • x.val = x.val) ∧
      Module.finrank K F = Nat.card (divisionRep A (ℓ^2)).range ∧
      Module.finrank ℚ (rationalField F) ≤ d * ℓ^(2*(2*A.dim)^2) := by
  have hp : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hn : 0 < ℓ^2 := pow_pos hp 2
  letI : NeZero (ℓ^2) := ⟨hn.ne'⟩
  obtain ⟨F,hF,hker,hdeg,red,hinj⟩ := division_field_exact A (ℓ^2) hn analytic
  refine ⟨F,hF,hker,?_,hdeg,?_⟩
  · intro σ
    rw [hker]
    exact divisionRep_ker A (ℓ^2) σ
  · letI : FiniteDimensional K F := hF
    rw [rationalField_degree, hdeg]
    apply Nat.mul_le_mul hd
    refine (Nat.card_le_card_of_injective red hinj).trans ?_
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
      ZMod.card, ← pow_mul, ← pow_mul]
    exact le_of_eq (by ring)

end Q473.CE74.Tower2340
