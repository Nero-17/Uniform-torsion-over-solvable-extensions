import RepRestriction08
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_rep_frame09 {g d : ℕ}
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
        ∀ (V : Type) [AddCommGroup V] [Module (AlgebraicClosure ℚ_[p]) V]
          (B : Module.Basis (Fin (2*g)) (AlgebraicClosure ℚ_[p]) V),
        let ρ := τ.comp S.subtype
        (∀ v : V, (∀ a : S, (ρ a).val.map j *ᵥ B.equivFun v = B.equivFun v) → v = 0) ∧
        ∀ v : V, v ≠ 0 → ∃ a : S,
          (ρ a).val - 1 ∈ Set.range (fun b : Mat (2*g) p => (p : ℤ_[p])^2 • b) ∧
          ¬ ∃ z : AlgebraicClosure ℚ_[p], (ρ a).val.map j *ᵥ B.equivFun v = B.equivFun (z • v) := by
  obtain ⟨E,hE⟩ := actual_rep_restriction08 (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i τ U J j S inc V _ _ B ρ
  have cover : U ≤ S.map τ := by
    calc
      U = J.map τ := (hE i).1.symm
      _ ≤ S.map τ := Subgroup.map_mono inc
  obtain ⟨fixed,detect⟩ := (hE i).2 S cover
  constructor
  · intro v hv
    apply B.equivFun.injective
    rw [map_zero]
    exact fixed (B.equivFun v) hv
  · intro v hv
    have nz : B.equivFun v ≠ 0 := by
      intro eq
      exact hv (B.equivFun.injective (eq.trans (map_zero B.equivFun).symm))
    obtain ⟨a,ha,move⟩ := detect (B.equivFun v) nz
    refine ⟨a,ha,?_⟩
    rintro ⟨z,hz⟩
    exact move ⟨z,hz.trans (map_smul B.equivFun z v)⟩

end Q473Plus.Effect.RankTables
