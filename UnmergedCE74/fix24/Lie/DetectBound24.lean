import ActualFinite12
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

theorem actual_detect_bound24 {g d : ℕ}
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
      ∃ n : ℕ, 0 < n ∧ ∀ S : Subgroup (Gal i.K), J ≤ S → ∀ k : ℕ,
        (∀ a : S, ∀ j, (p : ℤ_[p]) ^ k ∣ ((τ a.val).val *ᵥ x) j - x j) → k < n := by
  obtain ⟨E,hE⟩ := actual_finite_detect12 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J x prim
  have hx : x ≠ 0 := by
    intro he
    obtain ⟨j,hj⟩ := prim
    apply hj
    rw [he]
    exact dvd_zero _
  obtain ⟨n,hn,a,hne⟩ := hE i J le_rfl x hx
  refine ⟨n,hn,?_⟩
  intro S inc k fixed
  by_contra! hnk
  apply hne
  funext j
  have hd := dvd_trans (pow_dvd_pow (p : ℤ_[p]) hnk) (fixed ⟨a.val,inc a.property⟩ j)
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hd
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply] using hd

end Q473Plus.Effect.RankTables
