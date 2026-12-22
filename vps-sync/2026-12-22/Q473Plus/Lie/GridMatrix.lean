import Q473Plus.Lie.GridReduction
import Q473Plus.Lie.MatrixOperator
import Q473Plus.Lie.GridNorm
import Q473Plus.Lie.ScalarExtension
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact Q473Plus.Exact.Words
set_option maxHeartbeats 1200000 in
theorem grid_matrix {p genus d₀ : ℕ} [Fact p.Prime]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (U : Subgroup (Mat (2*genus) p)ˣ)
    (S : Set (Mat (2*genus) p))
    (sand : ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich S U (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O S (Nat.log p D₀)))
    {h k : ℕ}
    (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ primaryExponent theory mb C D₀ genus d₀ h p := by
  let modT : Module ℤ_[p] (WeightEnd p (2*genus)) := Module.compHom (WeightEnd p (2*genus)) (algebraMap ℤ_[p] ℚ_[p])
  let towerT : IsScalarTower ℤ_[p] ℚ_[p] (WeightEnd p (2*genus)) := ⟨fun a b c => by
    change (algebraMap ℤ_[p] ℚ_[p] a * b) • c = algebraMap ℤ_[p] ℚ_[p] a • b • c
    rw [mul_smul]⟩
  let contT : ContinuousSMul ℤ_[p] (WeightEnd p (2*genus)) := by
    constructor
    change Continuous (fun z : ℤ_[p] × (WeightEnd p (2*genus)) => (z.1 : ℚ_[p]) • z.2)
    exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  have ultra : IsUltrametricDist (WeightEnd p (2*genus)) := by
    constructor
    intro x y z
    simp only [dist_eq_norm]
    rw [show x-z = x-y+(y-z) by abel]
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
    intro a
    rw [ContinuousLinearMap.add_apply,max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
      ((x-y).le_opNorm a) ((y-z).le_opNorm a))
  obtain ⟨E,s,c⟩ := grid_scalar_extension (matrixOperator (2*genus) p) matrixOperator_apply
  exact @grid_reduction p genus d₀ _ (WeightEnd p (2*genus)) _ _ _ _ _ theory mb (matrixOperator (2*genus) p) (weightOperator_continuous _ _)
    (weightOperator_injective _ _) (weightOperator_small _ _) C D₀ v prim U E s c S sand integers
    frame h k (matrixRowMap v) (matrixRowMap_coord v) modT towerT (@Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (WeightEnd p (2*genus)) _ _ _ _ _ _ _ _ modT _ towerT) contT ultra (grid_operator_inputs p _).2 ref level fixed
end Q473Plus.Lie.Grid.Model
