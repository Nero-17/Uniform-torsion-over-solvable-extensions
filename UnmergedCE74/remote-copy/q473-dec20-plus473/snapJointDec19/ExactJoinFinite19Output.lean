import ExactJoinLie19Output
import Q473Plus.Effect.TwoSlices

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank

theorem two_slice_prime_supported {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨ (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (cube : CubeMinimaReference) :
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    Supported g d (primeCutoff C D g d) := by
  intro families ranks slices D C
  have cov : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨ (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b, ∃ k ≤ ranks a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ slices a b k := by
    intro a b hab j
    obtain ⟨B,P,W,k,hk,F,mem,nz⟩ := ambient a b hab j
    exact ground_corner_tables j (tables a b) (volume_of_cube cube) W.variety
      ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz

  apply catalog_prime_support analytic ss poincare quotients
  · rw [show 2*g*g = 2*g^2 by ring]
    exact cov _ _ (.inl ⟨rfl,rfl⟩)
  · exact cov _ _ (.inr ⟨rfl,rfl⟩)
  · exact fun k _ => volume_of_cube cube k
def sliceDegree19 (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (a b : ℕ) : ℕ :=
  let family := cornerCatalog (rank (2*a) b) (tables (2*a) b)
  candidateBound (family.sup Sigma.fst) a (tableSlice family)

def sliceDisc19 (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (g d : ℕ) : ℕ :=
  let family := cornerCatalog (rank g (d*3^((2*g)^4))) (tables g (d*3^((2*g)^4)))
  catalogDisc (family.sup Sigma.fst) (2*g) (tableSlice family)

end Q473Plus.Effect.RankTables

namespace Q473Plus.Lie
open Grid.Model Q473Plus.Exact Q473Plus.Exact.Words
open Q473.Main Q473.DepthBridge Q473.PrimeBridge Q473.Variety Q473.Fields

open Q473Plus.Effect.RankTables Q473.ModelBridge Q473.Division Q473.Rank
open Q473Plus.Effect.CornerTransport Q473Plus.Effect
theorem greenberg_output_from_two_slices (levi : LeviReference) (white : WhiteheadReference)
    (C : ℕ → ℕ → ℕ) (D g d : ℕ)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (ss : GroundSemisimplicity) (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨ (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (cube : CubeMinimaReference)
    (first : C (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)) =
      sliceDegree19 rank tables (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)))
    (disc : D = sliceDisc19 rank tables g d)
    (localData : ∀ (p : ℕ) [Fact p.Prime], p ≤ primeCutoff C D g d →
      FreeLieReferences p ∧
      ∃ (E : ∀ i : Member g d, LayerCoordinates p (Fin (2*g)) i.variety.Points)
        (S : Member g d → Set (Mat (2*g) p)),
      (∀ i, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S i)
        (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range)
        (p : ℤ_[p]) (primaryDepth C D g d p)
        (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r) ∧
      (∀ i, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
        FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
        ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S i) (Nat.log p D))))
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → primeCutoff C D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        greenberg_layerBound (decomposition_of_references levi white) C D g d h ∧
      greenberg_layerBound (decomposition_of_references levi white) C D g d h ≤
        2^(greenberg_growthCoefficient (decomposition_of_references levi white) C D g d * 2^h) := by
  refine greenberg_output_from_grid levi white C D g d analytic ?_ localData i
  unfold primeCutoff
  rw [first, disc]
  exact two_slice_prime_supported analytic ss poincare quotients rank tables ambient cube

#print axioms greenberg_output_from_two_slices
end Q473Plus.Lie
