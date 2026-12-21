import DetectBound24
import DerivedFix24
import TateZero12
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_image_detect24 {g d : ℕ}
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
    ∃ E : ∀ i : Member g d, LayerCoordinates p (Fin (2*g)) i.variety.Points,
      ∀ i : Member g d,
      let τ := LayerCoordinates.representation (Gal i.K) (E i)
      let U := principalTwo p (2*g) τ.range
      let J := U.comap τ
      ∀ x : Fin (2*g) → ℤ_[p], (∃ i, ¬ (p : ℤ_[p]) ∣ x i) →
      ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup (Gal i.K), J.map τ ≤ H.map τ →
        ∀ k : ℕ, n ≤ k →
        ¬ (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
          (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) := by
  obtain ⟨E,hE⟩ := actual_detect_bound24 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J x prim
  obtain ⟨n,hn,bound⟩ := hE i x prim
  refine ⟨n, hn, ?_⟩
  intro H cover k hnk fixed
  apply (Nat.not_lt_of_ge hnk)
  apply bound J le_rfl k
  intro a j
  exact derived_image_fixed24 τ H (J.map τ) cover x fixed (τ a.val)
    ⟨a.val, a.property, rfl⟩ j

end Q473Plus.Effect.RankTables
