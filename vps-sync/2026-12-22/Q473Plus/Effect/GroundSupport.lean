import Q473Plus.Effect.SemisimpleTrace
import Q473Plus.Effect.CatalogSupport
namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open Q473.Main Q473.ModelBridge Q473.GroupTheory Q473Plus.Lie.Primes Swap
open Q473.DepthBridge Q473.PrimeBridge Q473.Variety

open scoped TensorProduct
open Q473.PolarBridge AlgebraicGeometry

theorem ground_catalog_support {g d D : ℕ}
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : CornerTransport.Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (splitOrder : ∀ j : Member g d, MemberSplitOrder (chosenHomology comparison)
      (fun a => homologyCoordinates (chosenTorus comparison a).rank) j D) :
    Supported g d (max (candidateBound rankCap (2*g^2) catalog) (max D (2*g+1))) := by
  refine catalog_support comparison quotients rankCap catalog ?_ estimate splitOrder
  intro j
  obtain ⟨k,hk,E,mem⟩ := coverage j
  refine ⟨k,hk,E,mem,?_⟩
  let F : IntermediateField j.K (AlgebraicClosure j.K) := ⊥
  let : NumberField F := NumberField.of_module_finite j.K F
  obtain ⟨B⟩ := exists_pullback_model j.variety (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have : IsSemisimpleRing (ℚ ⊗[ℤ] productOrder j) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  obtain ⟨_, _, _, _, _, _, _, free, finite⟩ :=
    fixedRational (IntegralComparison.actions comparison.integral) j.variety F
  exact semisimple_table_nondegenerate E

end Q473Plus.Effect.RankTables
