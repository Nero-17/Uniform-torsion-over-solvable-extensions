import MetricFieldTower
import Q473.Variety.Open
import Q473.Variety.Exact
import ExactJoinTerminal19PowerPoints

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

set_option maxHeartbeats 1800000 in
theorem levelWeil473 {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
    (analytic : GeometricUniformisation) (X : AbelianVariety K)
    (u d : ℕ) (large : 48 * X.dim < 3^u) (small : Module.finrank ℚ K ≤ d)
    (ι : k →+* AlgebraicClosure K) (ζ : k) (gen : Subfield.closure ({ζ} : Set k) = ⊤)
    (pair : ↥(division X.Points (3^u)) → ↥(division X.Points (3^u)) → AlgebraicClosure K)
    (value : ∃ x y, pair x y = ι ζ)
    (equivariance : ∀ (σ : Field.absoluteGaloisGroup K) (x y x' y' : ↥(division X.Points (3^u))),
      σ • x.val = x'.val → σ • y.val = y'.val → (AlgEquiv.toRingEquiv σ) (pair x y) = pair x' y') :
    12 * (4 * X.dim) < 3^u ∧
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      L.fixingSubgroup = (metricLevelStabilizer X (3^u) :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∧
      ∃ alg : Algebra k ↥L, letI : Algebra k ↥L := alg
        (∀ a : k, (algebraMap k ↥L a).val = ι a) ∧ FiniteDimensional k ↥L ∧
        Module.finrank k ↥L ≤ d * (((3^u)^(2*X.dim))^((3^u)^(2*X.dim))) := by
  obtain ⟨j, uniform, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 X
  let e := (X.divisionEquiv j uniform (3^u) (by positivity)).toEquiv
  letI : Finite ↥(division X.Points (3^u)) := Finite.of_injective e e.injective
  obtain ⟨L, fin, fix, tower⟩ := metric_field_tower X (3^u) (2*X.dim) d e small
    (fun x => X.point_stabilizer_isOpen x.val)
  have hz : ι ζ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, fix]
    intro σ
    obtain ⟨x,y,hxy⟩ := value
    rw [← hxy]
    exact equivariance σ.val x y x y (σ.property x) (σ.property y)
  have full : ⊤ ≤ L.toSubfield.comap ι := by
    rw [← gen]
    exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hz)
  let inclusion : k →+* ↥L := ι.codRestrict L.toSubfield (fun a => full (by trivial : a ∈ (⊤ : Subfield k)))
  letI : Algebra k ↥L := inclusion.toAlgebra
  exact ⟨by omega, L, fin, fix, inferInstance, fun _ => rfl, tower k⟩

#print axioms levelWeil473
end Q473Plus.Effect.RankTables


