import RepQuot04
import ForbidActual
import CharBasis04
open NormedSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank Matrix

theorem actual_rep_forbid05 {g d : ℕ}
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
      let U := principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K) (E i)).range
      let n := primaryDepth C D g d p
      let π := Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin (2*g))).toMonoidHom
      let j := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
      (∀ (W : Subgroup (Mat (2*g) p)ˣ) (v : Fin (2*g) → AlgebraicClosure ℚ_[p]), v ≠ 0 →
        (∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (u : Mat (2*g) p).map j *ᵥ v = z • v) →
        (¬ U.map π ≤ W.map π) ∧
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L ∧ 0 < Module.finrank ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ 2*g ∧ ∃ O : Q473Plus.Lie.LocalIntegers p L,
        ∃ (u : Fin (2*g) → O.V) (i : Fin (2*g)), u i = 1 ∧
          (∀ a : W, ∃ c : O.V,
            (a.val : Mat (2*g) p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u) ∧
          ∀ j : Fin (Module.finrank ℚ_[p] L),
            O.basis.repr (O.basis j * u i) j = 1 ∧
            ∀ n : ℕ, 0 < n →
              PadicInt.toZModPow (p := p) n (O.basis.repr (O.basis j * u i) j) ≠ 0) ∧
      ∀ (T : Type) [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
        [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
        (r : ℕ), r ≤ (2*g)^2 →
        ∀ (ι : Mat (2*g) p →+* T), Continuous ι → Function.Injective ι →
        (∀ b : Mat (2*g) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
          (expSeries ℚ_[p] T).radius) →
        ∀ (c : ℕ) (x : RepVar r (2*g) → ℤ_[p]), (∃ l, ¬ (p : ℤ_[p]) ∣ vectorAt x l) →
        (∀ u ∈ U, ∃ w : Fin r → ℤ_[p], ∃ X : Mat (2*g) p, repLin (matrices x) w = (p : ℤ_[p])^c • X ∧
          (∃ a : Mat (2*g) p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (u : Mat (2*g) p)) →
        Function.Injective j →
        ∀ F : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*g) → AlgebraicClosure ℚ_[p]),
        (∀ z : ℚ_[p], F (algebraMap ℚ_[p] T z) =
          algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p])
            (Fin (2*g) → AlgebraicClosure ℚ_[p])) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z)) →
        (∀ X w, F (ι X) w = X.map j *ᵥ w) →
        (∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
          repLin (matrices x) u * repLin (matrices x) v -
          repLin (matrices x) v * repLin (matrices x) u) →
        ∃ l, ∃ y ∈ layer (op (evRep x) repB) ⊤ ((2*g)^2),
          ¬ (p : ℤ_[p])^(greenbergRepBound (2*g)*(n+c)) ∣ (repLin (matrices x) y *ᵥ vectorAt x) l := by
  obtain ⟨E, hE⟩ := actual_no_line_of_image_inclusion (g := g) (d := d)
    analytic ss poincare quotients rank tables p C D coverage estimate ref deg disc
  refine ⟨E, ?_⟩
  intro i U n π j
  constructor
  · intro W v hv line
    exact ⟨fun h => hE i W h v hv line, Nearby.character_basis_primitive04 W v hv line⟩
  · intro T _ _ _ _ _ r hr ι ct inj small c x prim logs hj F scalar compat rep
    exact greenberg_rep_quotient_detect hr ι ct inj small (primaryDepth_spec C D g d p).1
      c x prim U logs j hj F scalar compat rep (hE i)

end Q473Plus.Effect.RankTables

