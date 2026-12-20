import MetricFixedClassCount
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}
  (X : AbelianVariety K) (N : ℕ) (F : FineHilbertRepresentation q) (W : Type)

theorem metricClassificationFromOneField
    (L : IntermediateField K (AlgebraicClosure K))
    (fix : L.fixingSubgroup = (metricLevelStabilizer X N :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    [alg : Algebra k ↥L]
    (classes : W ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L)))) :
    MetricFixedClassification X N F W := by
  intro M _ hM
  have e : M = L := by
    calc
      M = IntermediateField.fixedField M.fixingSubgroup :=
        (InfiniteGalois.fixedField_fixingSubgroup M).symm
      _ = IntermediateField.fixedField L.fixingSubgroup := by rw [hM, fix]
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  subst M
  exact ⟨alg, ⟨classes⟩⟩

#print axioms metricClassificationFromOneField
end Q473Plus.Effect.RankTables
