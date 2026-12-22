import Q473Plus.Effect.WeilCoefficients
import Q473Plus.Effect.SymplecticOnto
import Q473Plus.Effect.StandardMarking
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety
variable {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
    {n N : ℕ} [NeZero N] {W : Type} [AddCommGroup W]

noncomputable def rootPairing (b : ↥(division X.Points N) →+ ↥(division X.Points N) →+ W)
    (l : W ≃+ ZMod N) (χ : ZMod N ≃+ Additive (rootsOfUnity N (AlgebraicClosure K)))
    (x y : ↥(division X.Points N)) : AlgebraicClosure K := (χ (l (b x y))).toMul.val.val

theorem marked_coefficients (hn : 0 < n)
    (b : ↥(division X.Points N) →+ ↥(division X.Points N) →+ W)
    (l : W ≃+ ZMod N) (χ : ZMod N ≃+ Additive (rootsOfUnity N (AlgebraicClosure K)))
    (α : SymplecticCoordinates n N → ↥(division X.Points N))
    (standard : ∀ x y, l (b (α x) (α y)) = standardPair x y)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) x y,
      rootPairing X b l χ (divisionGalois X N σ x) (divisionGalois X N σ y) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ) (rootPairing X b l χ x y))
    {R : Type} (c : R → AlgebraicClosure K)
    (hc : ∀ r, c r ∈ IntermediateField.adjoin ℚ {ζ : AlgebraicClosure K | ζ^N = 1})
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (fixed : ∀ σ : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K,
      ∀ x : ↥(division X.Points N), restrictLevel F σ • x.val = x.val) :
    ∀ r, c r ∈ rationalField F := by
  letI := rationalField_galois F
  refine weil_coefficients F X N (rootPairing X b l χ) ?_ equiv fixed c hc
  apply symplectic_weil_onto hn _ α χ
  intro x y
  unfold rootPairing
  rw [standard]
  rfl
end Q473Plus.Effect.RankTables
