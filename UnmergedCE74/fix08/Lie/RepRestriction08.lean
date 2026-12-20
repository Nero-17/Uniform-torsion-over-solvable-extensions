import RepImage06
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_rep_restriction08 {g d : ℕ}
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
      J.map τ = U ∧
      ∀ S : Subgroup (Gal i.K), U ≤ S.map τ →
        (∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p],
          (∀ a : S, (τ a.val).val.map j *ᵥ v = v) → v = 0) ∧
        ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p], v ≠ 0 →
          ∃ a : S, (τ a.val).val - 1 ∈ Set.range (fun b : Mat (2*g) p => (p : ℤ_[p])^2 • b) ∧
            ¬ ∃ z : AlgebraicClosure ℚ_[p], (τ a.val).val.map j *ᵥ v = z • v := by
  obtain ⟨E,hE⟩ := actual_rep_image06 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J j
  obtain ⟨image,level,_,detect⟩ := hE i
  refine ⟨image,?_⟩
  intro S cover
  have lift : ∀ a : J, ∃ b : S, τ b.val = τ a.val := by
    intro a
    obtain ⟨b,hb,eq⟩ := cover (show τ a.val ∈ U from a.property)
    exact ⟨⟨b,hb⟩,eq⟩
  constructor
  · intro v fixed
    by_contra hv
    obtain ⟨a,ha⟩ := detect v hv
    obtain ⟨b,eq⟩ := lift a
    exact ha ⟨1,by rw [one_smul, ← eq]; exact fixed b⟩
  · intro v hv
    obtain ⟨a,ha⟩ := detect v hv
    obtain ⟨b,eq⟩ := lift a
    obtain ⟨m,hm⟩ := level a
    refine ⟨b,?_,?_⟩
    · rw [eq]
      exact ⟨m,hm.symm⟩
    · rw [eq]
      exact ha

end Q473Plus.Effect.RankTables
