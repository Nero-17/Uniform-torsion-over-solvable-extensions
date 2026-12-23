import TowerGreenbergCatalog
import TowerDepthSource
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem compose_d9_lower_part2 {g d : ℕ} (theory : ∀ r, Decomposition r)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (i : Member g d) (h : ℕ) (primes : Finset ℕ)
    (hp : ∀ p ∈ primes, Nat.Prime p)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    ∀ p, ∀ hmem : p ∈ primes,
    let hpInst : Fact p.Prime := ⟨hp p hmem⟩
    let uniform := analytic_from_geometric_uniformisation analytic
    let ρ := chosenHomology uniform.1 (g := g) (d := d)
    let T := chosenTorus uniform.1 (g := g) (d := d)
    let b := fun j => homologyCoordinates (T j).rank
    let free : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
    let finite : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
    let E := fun j => torusFamily ρ T j p (b j)
    let S := fun j => Set.range (linComb (basisMatrices ρ b j) :
      (Fin (Module.finrank ℤ (MemberOrder j)) → ℤ_[p]) → Mat (2*g) p)
    let n := primaryDepth C D g d p
    let e := greenbergPrimaryExponent theory C D g d h p
    let X := ↥(i.variety.fieldTorsion (solvableLayer i.K h))
    let sand := ∀ j : Member g d, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S j)
      (principalTwo p (2*g) (LayerCoordinates.representation (Gal j.K) (E j)).range)
      (p : ℤ_[p]) n (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r
    let frame := ∀ j : Member g d, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S j) (Nat.log p D))
    sand ∧ frame ∧
      (Nat.log p D + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) < n) ∧
      (Primary g d p h e) ∧
      (∀ k : ℕ, ∀ x : X, addOrderOf x = p^k → k ≤ e) ∧
      (∀ x : ↥(primaryPart X p), (p^e) • x = 0) ∧
      Nonempty (↥(primaryPart X p) ↪ {x : X // (p^e) • x = 0}) := by
  intro D C p hmem hpInst uniform ρ T b free finite E S n e X sand frame
  let c : IntegralComparison := uniform.1.integral
  have hs : sand := by
    exact actual_sandwich ρ T b uniform.1 ss
        (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))
        p (rank (2*(2*g^2)) (d*p^(2*(2*g)^2))) (tables _ _) (coverage _ _)
        (fun k _ => estimate k) (primaryDepth C D g d p)
        (lt_of_lt_of_le (by decide : 0 < 2) (primaryDepth_spec C D g d p).1)
  have hf : frame := by
    intro j L _ _ O
    have geo := analytic_decomposition_of_isogenies uniform.1
      (isogenyDecomposition_of_geometric analytic
        (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
        (geometricIsogenyDecomposition poincare))
      (betti_realization_of_uniform_analytic uniform) g d
    let A := basisMatrices ρ b j
    exact Swap.actual_frame ρ b j (geo j) (Matrix.of fun s t => (A s * A t).trace)
      (fun _ _ => rfl) (member_gram_ne_zero j uniform.1 ss)
      (catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j) L O
  have fixed : Primary g d p h e := greenberg_grid_primary theory C D h (ref p) E S hs hf
  have kill : ∀ x : ↥(primaryPart X p), (p^e) • x = 0 :=
    primary_field_layer fixed i.variety i.dimension i.degree i.nonCM
  refine ⟨hs, hf, (primaryDepth_spec C D g d p).2, fixed,
    towerDepth_of_primary (hp p hmem) fixed i, kill, ?_⟩
  refine ⟨⟨fun x => ⟨x.val, congrArg Subtype.val (kill x)⟩, ?_⟩⟩
  intro x y eq
  have hxy := congrArg (fun z : {x : X // (p^e) • x = 0} => z.val) eq
  exact Subtype.ext hxy

end Q473Plus.Effect.RankTables
