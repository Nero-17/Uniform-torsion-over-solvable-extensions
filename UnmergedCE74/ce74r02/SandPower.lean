import ExactJoinEnd19Applications
import LieActual473Near
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge Q473.Rank
open Q473.PolarBridge Q473.Polar Coleman CornerTransport Q473Plus.Lie Q473Plus.Lie.Primes Matrix
open Q473.Division Q473.GroupTheory Q473Plus.Lie.Grid.Model Q473Plus.Lie.Nearby

variable {g d : ℕ} {count : ℕ → ℕ → ℕ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

theorem end19_forbid_powers {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (T : ∀ i, TorusAction i (ρ i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (quotients : HasFiniteQuotients)
    (p : ℕ) [Fact p.Prime]
    (arith : End19Models count (2*(2*g^2)) (d*p^(2*(2*g)^2)))
    (k : ℕ) (hk : 0 < k) (i : Member g d) (W : Subgroup (Mat (2*g) p)ˣ) (a : ℕ) :
    let A := end19Tables count (2*(2*g^2)) (d*p^(2*(2*g)^2))
    let S := Set.range (linComb (basisMatrices ρ b i) :
      (Fin (Module.finrank ℤ (MemberOrder i)) → ℤ_[p]) → Mat (2*g) p)
    let U := principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K)
      (torusFamily ρ T i p (b i))).range
    a + Nat.log p (candidateBound (A.sup Sigma.fst) (2*g^2) (tableSlice A)) < k →
    (∀ u ∈ U, ∃ w ∈ W, ∀ j l, (p : ℤ_[p])^k ∣ w.val j l - u.val j l) →
    (∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
      ∀ O : LocalIntegers p L,
        Nonempty (Nearby.SplitFrame O S a)) →
    ∀ x : Fin (2*g) → AlgebraicClosure ℚ_[p], x ≠ 0 →
      ¬ ∀ w ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (w : Mat (2*g) p).map
        ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
          (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x := by
  intro A S U depth cover frame
  refine Nearby.forbid_of_entrywise_cover U W S _ _ _ depth cover ?_ frame
  intro r hr hr'
  exact end19_sandwich ρ T b analytic ss cube quotients p arith k hk i r hr hr'

#print axioms end19_forbid_powers
end Q473Plus.Effect.RankTables

