import Main03Next

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Legendre473

namespace Q473.Legendre473

set_option backward.isDefEq.respectTransparency false in
theorem main03_geometrically_reduced : GeometricallyReduced legendreToBase := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let p := pullback.fst legendreToBase y
  have chart (b : Bool) :
      AlgebraicGeometry.IsIntegral (pullback (legendreIn b) p) := by
    haveI : GeometricallyIntegral (legendreIn b ≫ legendreToBase) := by
      rw [legendreIn_toBase]
      exact chart_geometricallyIntegral b
    exact GeometricallyIntegral.geometrically_isIntegral
      (f := legendreIn b ≫ legendreToBase) y _ _
      ((IsPullback.of_hasPullback (legendreIn b) p).paste_vert
        (IsPullback.of_hasPullback legendreToBase y))
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro z
  obtain ⟨b, hb⟩ : ∃ b : Bool, p z ∈ Set.range (legendreIn b) := by
    rcases legendre_jointly_surjective (p z) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hz : z ∈ Set.range (pullback.snd (legendreIn b) p) := by
    rw [IsOpenImmersion.range_pullbackSnd]
    exact hb
  obtain ⟨w, rfl⟩ := hz
  letI := chart b
  exact isReduced_of_injective _
    (asIso <| (pullback.snd (legendreIn b) p).stalkMap w).commRingCatIsoToRingEquiv.injective

end Q473.Legendre473

open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
open Q473.Legendre473 AlgebraicGeometry
theorem main03_logarithmic_reduced {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → GradedFreeLieReferences p)
    (hg : 0 < g) (hd : 0 < d) (proper : IsProper legendreToBase)

    (o : Q473.Variety.Law.Operations legendreObject)
    (check : Q473.Variety.Law.FieldCheck o)
    (c : Terminal21Coordinates (main03Curve proper main03_geometrically_reduced o check)) (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd (main03Curve proper main03_geometrically_reduced o check) ι →
      _root_.IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j))
    (h : ℕ) :
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∃ j : Member g d,
      (2*g*2^h : ℕ) ≤ Real.logb 2 (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) ∧
      Real.logb 2 (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) ≤
        (greenberg_growthCoefficient theory C D g d * 2^h : ℕ) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  exact main03_logarithmic_legendre levi white analytic ss poincare quotients
    count positive cube ref hg hd proper main03_geometrically_reduced o check c ι singularModulus h

end Q473Plus.Effect.RankTables

