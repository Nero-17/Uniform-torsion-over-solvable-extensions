import ExactJoinLie19Data
import ExactJoinFinite19Output
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace Q473Plus.Lie
open Grid.Model Q473Plus.Exact Q473Plus.Exact.Words
open Q473.Main Q473.DepthBridge Q473.PrimeBridge Q473.Variety Q473.Fields

open Q473Plus.Effect.RankTables Q473.ModelBridge Q473.Division Q473.Rank
open Q473Plus.Effect.CornerTransport Q473Plus.Effect
theorem greenberg_output_from_local_slices (levi : LeviReference) (white : WhiteheadReference)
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
    (small : ∀ (p : ℕ) [Fact p.Prime], p ≤ primeCutoff C D g d →
      FreeLieReferences p ∧
      C (2*g^2) (d*p^(2*(2*g)^2)) = sliceDegree19 rank tables (2*g^2) (d*p^(2*(2*g)^2)) ∧
      ∀ j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)),
        ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
          (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank (2*(2*g^2)) (d*p^(2*(2*g)^2)) ∧
          ∃ U : Coordinates (1 : groundOrder W.variety) k,
            regularCoefficients U ∈ tables (2*(2*g^2)) (d*p^(2*(2*g)^2)) k ∧
              (tableTrace (regularCoefficients U)).det ≠ 0)
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → primeCutoff C D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        greenberg_layerBound (decomposition_of_references levi white) C D g d h ∧
      greenberg_layerBound (decomposition_of_references levi white) C D g d h ≤
        2^(greenberg_growthCoefficient (decomposition_of_references levi white) C D g d * 2^h) := by
  refine greenberg_output_from_two_slices levi white C D g d analytic ss poincare quotients
    rank tables ambient cube first disc ?_ i
  intro p inst hp
  obtain ⟨ref,deg,smallP⟩ := small p hp
  let families := fun a b => cornerCatalog (rank a b) (tables a b)
  let ranks := fun a b => (families a b).sup Sigma.fst
  let slices := fun a b => tableSlice (families a b)
  refine greenberg_local_data (g := g) (d := d) analytic ss poincare quotients
    ranks slices p C D ?_ (volume_of_cube cube) ref deg disc
  intro a b hab j
  have entry : ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
      (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ U : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients U ∈ tables a b k ∧ (tableTrace (regularCoefficients U)).det ≠ 0 := by
    rcases hab with ⟨rfl,rfl⟩ | h
    · exact smallP j
    · exact ambient _ _ (.inr h) j
  obtain ⟨B,P,W,k,hk,U,mem,nz⟩ := entry
  exact ground_corner_tables j (tables a b) (volume_of_cube cube) W.variety
    ((GroundFactor.left P).trans (GroundFactor.first W)) U hk mem nz

#print axioms greenberg_output_from_local_slices
end Q473Plus.Lie
