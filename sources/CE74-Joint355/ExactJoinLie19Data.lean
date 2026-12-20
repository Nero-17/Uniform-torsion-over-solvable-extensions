import ExactJoinLie19Output
import Q473Plus.Effect.CatalogGrid
import Q473Plus.Effect.ActualSandwich
import Q473Plus.Effect.MemberDisc
import Q473Plus.Lie.ActualFrame
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem greenberg_local_data {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (p : ℕ) [Fact p.Prime] (C : ℕ → ℕ → ℕ) (D : ℕ)
    (coverage : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*p^(2*(2*g)^2)) ∨
      (a = g ∧ b = d*3^((2*g)^4))) → ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : FreeLieReferences p)
    (deg : C (2*g^2) (d*p^(2*(2*g)^2)) =
      candidateBound (rank (2*(2*g^2)) (d*p^(2*(2*g)^2))) (2*g^2)
        (tables (2*(2*g^2)) (d*p^(2*(2*g)^2))))
    (disc : D = catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))) :
      FreeLieReferences p ∧
      ∃ (E : ∀ i : Member g d, LayerCoordinates p (Fin (2*g)) i.variety.Points)
        (S : Member g d → Set (Mat (2*g) p)),
      (∀ i, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S i)
        (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range)
        (p : ℤ_[p]) (primaryDepth C D g d p)
        (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r) ∧
      (∀ i, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
        FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
        ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S i) (Nat.log p D))) := by
  refine ⟨ref,?_⟩
  let uniform := analytic_from_geometric_uniformisation analytic
  let c : IntegralComparison := uniform.1.integral
  let ρ := chosenHomology uniform.1 (g := g) (d := d)
  let T := chosenTorus uniform.1 (g := g) (d := d)
  let b := fun j => homologyCoordinates (T j).rank
  letI : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
  letI : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
  refine ⟨fun j => torusFamily ρ T j p (b j),fun j =>
    Set.range (linComb (basisMatrices ρ b j) :
      (Fin (Module.finrank ℤ (MemberOrder j)) → ℤ_[p]) → Mat (2*g) p),?_,?_⟩
  · rw [deg]
    exact actual_sandwich ρ T b uniform.1 ss
      (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))
      p (rank (2*(2*g^2)) (d*p^(2*(2*g)^2))) (tables _ _) (coverage _ _ (.inl ⟨rfl,rfl⟩))
      (fun k _ => estimate k) (primaryDepth C D g d p)
      (lt_of_lt_of_le (by decide : 0 < 2) (primaryDepth_spec C D g d p).1)
  · intro j L _ _ O
    rw [disc]
    have geo := analytic_decomposition_of_isogenies uniform.1
      (isogenyDecomposition_of_geometric analytic
        (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
        (geometricIsogenyDecomposition poincare))
      (betti_realization_of_uniform_analytic uniform) g d
    let A := basisMatrices ρ b j
    exact Swap.actual_frame ρ b j (geo j) (Matrix.of fun s t => (A s * A t).trace)
      (fun _ _ => rfl) (member_gram_ne_zero j uniform.1 ss)
      (catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4)) (.inr ⟨rfl,rfl⟩)) j) L O
#print axioms greenberg_local_data
end Q473Plus.Effect.RankTables


