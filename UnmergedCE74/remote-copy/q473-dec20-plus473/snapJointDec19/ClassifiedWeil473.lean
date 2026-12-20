import LevelWeil473
import MetricFixedClassCount
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables

set_option maxHeartbeats 1800000 in
theorem classifiedWeil473 {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
    (analytic : GeometricUniformisation) (X : AbelianVariety K)
    (u d : ℕ) (large : 48 * X.dim < 3^u) (small : Module.finrank ℚ K ≤ d)
    (ι : k →+* AlgebraicClosure K) (ζ : k) (gen : Subfield.closure ({ζ} : Set k) = ⊤)
    (pair : ↥(division X.Points (3^u)) → ↥(division X.Points (3^u)) → AlgebraicClosure K)
    (value : ∃ x y, pair x y = ι ζ)
    (equivariance : ∀ (σ : Field.absoluteGaloisGroup K) (x y x' y' : ↥(division X.Points (3^u))),
      σ • x.val = x'.val → σ • y.val = y'.val → (AlgEquiv.toRingEquiv σ) (pair x y) = pair x' y')
    {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}
    (F : FineHilbertRepresentation q) (W : Type)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K L →
      L.fixingSubgroup = (metricLevelStabilizer X (3^u) :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
      ∀ [alg : Algebra k ↥L], (∀ a : k, (algebraMap k ↥L a).val = ι a) →
        FiniteDimensional k ↥L →
        Module.finrank k ↥L ≤ d * (((3^u)^(2*X.dim))^((3^u)^(2*X.dim))) →
        Nonempty (W ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L))))) :
    MetricFixedClassification X (3^u) F W := by
  obtain ⟨_, L, fin, fix, alg, compat, finiteK, bound⟩ :=
    levelWeil473 analytic X u d large small ι ζ gen pair value equivariance
  intro M _ hM
  have h : M = L := by
    calc
      M = IntermediateField.fixedField M.fixingSubgroup :=
        (InfiniteGalois.fixedField_fixingSubgroup M).symm
      _ = IntermediateField.fixedField L.fixingSubgroup := by rw [hM, fix]
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  subst M
  letI : Algebra k ↥L := alg
  exact ⟨alg, realize L fin fix compat finiteK bound⟩

#print axioms classifiedWeil473
end Q473Plus.Effect.RankTables


