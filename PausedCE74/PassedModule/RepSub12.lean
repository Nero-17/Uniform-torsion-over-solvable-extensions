import RepLayer11
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_rep_sub12 {g d : ℕ}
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
      let j := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
      ∀ S : Subgroup (Gal i.K), J ≤ S →
        (∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p],
          (∀ a : S, (τ a.val).val.map j *ᵥ v = v) → v = 0) ∧
        (∀ x : Fin (2*g) → ℤ_[p], (∀ a : S, (τ a.val).val *ᵥ x = x) → x = 0) ∧
        ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p], v ≠ 0 →
          ∃ a : S, τ a.val ∈ U ∧ (τ a.val).val.map j *ᵥ v ≠ v := by
  obtain ⟨E,hE⟩ := actual_layer_restriction11 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J j S inc
  have fixed : ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p],
      (∀ a : S, (τ a.val).val.map j *ᵥ v = v) → v = 0 :=
    fun v hv => (hE i).1 v (fun a => hv ⟨a.val,inc a.property⟩)
  refine ⟨fixed,?_,?_⟩
  · intro x hx
    have hj : Function.Injective j :=
      (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp
        (IsFractionRing.injective ℤ_[p] ℚ_[p])
    have hz := fixed (fun k => j (x k)) (by
      intro a
      funext k
      simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
        using congrArg j (congrFun (hx a) k))
    funext k
    apply hj
    simpa using congrFun hz k
  · intro v hv
    obtain ⟨a,ha,_,move⟩ := (hE i).2 v hv
    exact ⟨⟨a,inc ha⟩,ha,move⟩

end Q473Plus.Effect.RankTables
