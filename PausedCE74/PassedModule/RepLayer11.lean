import RepFrame09
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_layer_restriction11 {g d : ℕ}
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
      (∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p],
        (∀ a : J, (τ a.val).val.map j *ᵥ v = v) → v = 0) ∧
      ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p], v ≠ 0 →
        ∃ a : Gal i.K, a ∈ J ∧ (τ a).val - 1 ∈
          Set.range (fun b : Mat (2*g) p => (p : ℤ_[p])^2 • b) ∧
          (τ a).val.map j *ᵥ v ≠ v := by
  obtain ⟨E,hE⟩ := actual_rep_frame09 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J j
  let B := Pi.basisFun (AlgebraicClosure ℚ_[p]) (Fin (2*g))
  obtain ⟨fixed,move⟩ := hE i J le_rfl (Fin (2*g) → AlgebraicClosure ℚ_[p]) B
  constructor
  · intro v hv
    have he := fixed (B.equivFun.symm v) (by
      intro a
      rw [B.equivFun.apply_symm_apply]
      exact hv a)
    exact (B.equivFun.apply_symm_apply v).symm.trans (by rw [he,map_zero])
  · intro v hv
    have nz : B.equivFun.symm v ≠ 0 := by
      intro eq
      exact hv (B.equivFun.symm.injective (eq.trans (map_zero B.equivFun.symm).symm))
    obtain ⟨a,ha,hm⟩ := move (B.equivFun.symm v) nz
    refine ⟨a.val,a.property,ha,?_⟩
    intro eq
    apply hm
    refine ⟨1,?_⟩
    rw [one_smul,B.equivFun.apply_symm_apply]
    exact eq

end Q473Plus.Effect.RankTables
