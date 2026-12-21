import RepForbid05
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_rep_image06 {g d : ℕ}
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
      (∀ a : J, ∃ b : Mat (2*g) p, (τ a.val).val - 1 = (p : ℤ_[p])^2 • b) ∧
      (∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p],
        (∀ a : J, (τ a.val).val.map j *ᵥ v = v) → v = 0) ∧
      ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p], v ≠ 0 →
        ∃ a : J, ¬ ∃ z : AlgebraicClosure ℚ_[p], (τ a.val).val.map j *ᵥ v = z • v := by
  obtain ⟨E,hE⟩ := actual_rep_forbid05 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J j
  have image : J.map τ = U := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact ha
    · intro u hu
      obtain ⟨a,ha⟩ := hu.1
      exact ⟨a,show τ a ∈ U from ha.symm ▸ hu,ha⟩
  have detect : ∀ v : Fin (2*g) → AlgebraicClosure ℚ_[p], v ≠ 0 →
      ∃ a : J, ¬ ∃ z : AlgebraicClosure ℚ_[p], (τ a.val).val.map j *ᵥ v = z • v := by
    intro v hv
    by_contra bad
    have line : ∀ a : J, ∃ z : AlgebraicClosure ℚ_[p], (τ a.val).val.map j *ᵥ v = z • v :=
      fun a => Classical.byContradiction (fun h => bad ⟨a,h⟩)
    have all : ∀ u ∈ U, ∃ z : AlgebraicClosure ℚ_[p], (u : Mat (2*g) p).map j *ᵥ v = z • v := by
      intro u hu
      rw [← image] at hu
      obtain ⟨a,ha,rfl⟩ := hu
      exact line ⟨a,ha⟩
    exact ((hE i).1 U v hv all).1 le_rfl
  refine ⟨image, ?_, ?_, detect⟩
  · intro a
    exact principalTwo_div p (2*g) τ.range ⟨τ a.val,a.property⟩
  · intro v fixed
    by_contra hv
    obtain ⟨a,ha⟩ := detect v hv
    exact ha ⟨1,by rw [one_smul]; exact fixed a⟩

end Q473Plus.Effect.RankTables
