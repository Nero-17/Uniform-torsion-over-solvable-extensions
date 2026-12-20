import ExactJoinLie19Data
import LieActual473Near
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_no_line_of_image_inclusion {g d : ℕ}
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
      let π := Units.map ((PadicInt.toZModPow (p := p) (primaryDepth C D g d p)).mapMatrix
        (m := Fin (2*g))).toMonoidHom
      ∀ i : Member g d, ∀ W : Subgroup (Mat (2*g) p)ˣ,
        (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range).map π ≤
          W.map π →
        ∀ x : Fin (2*g) → AlgebraicClosure ℚ_[p], x ≠ 0 →
          ¬ ∀ w ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (w : Mat (2*g) p).map
            ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
              (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x := by
  obtain ⟨_, E, S, sand, frame⟩ := greenberg_local_data (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro π i W inc
  refine Nearby.forbid_of_entrywise_cover _ W (S i) _ _ _ (primaryDepth_spec C D g d p).2
    ?_ (sand i) (frame i)
  intro u hu
  obtain ⟨w, hw, e⟩ := inc (show π u ∈
    (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range).map π
      from ⟨u, hu, rfl⟩)
  refine ⟨w, hw, ?_⟩
  intro j k
  let f := PadicInt.toZModPow (p := p) (primaryDepth C D g d p)
  have h : f (w.val j k) = f (u.val j k) :=
    Matrix.ext_iff.mpr (Units.ext_iff.mp e) j k
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker] at h
  unfold f at h
  rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h

#print axioms actual_no_line_of_image_inclusion
end Q473Plus.Effect.RankTables
