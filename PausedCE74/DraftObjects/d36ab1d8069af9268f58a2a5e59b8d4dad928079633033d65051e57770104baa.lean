import Tate102N3
import MetricActualField

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation) (L : IntermediateField K (AlgebraicClosure K))

theorem restriction106P3 (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : L, σ x.val = τ x.val) ↔ σ⁻¹ * τ ∈ L.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro he x hx
    change σ.symm (τ x) = x
    rw [← he ⟨x, hx⟩]
    exact σ.symm_apply_apply x
  · intro hm x
    have eq := hm x.val x.property
    change σ.symm (τ x.val) = x.val at eq
    exact (congrArg σ eq).symm.trans (σ.apply_symm_apply _)

theorem descend106P3
    (hL : L.fixingSubgroup = (metricLevelStabilizer A 3 :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : L, σ x.val = τ x.val) ↔
      geo7Rep A (geo12Frame A h) σ = geo7Rep A (geo12Frame A h) τ := by
  rw [restriction106P3 L, hL]
  change σ⁻¹ * τ ∈ metricLevelStabilizer A 3 ↔ _
  rw [← kernel102N3 A h, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

theorem actual106P3
    (ho : ∀ x : ↥(division A.Points 3),
      IsOpen {σ : Field.absoluteGaloisGroup K | σ • x.val = x.val}) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      (∀ σ τ : Field.absoluteGaloisGroup K, (∀ x : E, σ x.val = τ x.val) ↔
        geo7Rep A (geo12Frame A h) σ = geo7Rep A (geo12Frame A h) τ) ∧
      (∀ σ : Field.absoluteGaloisGroup K, (∀ x : E, σ x.val = x.val) ↔
        ∀ n : frame102N3 A, ∀ i, σ • (n i).val = (n i).val) := by
  letI : Finite ↥(division A.Points 3) :=
    Finite.of_equiv _ (geo12Frame A h).toEquiv
  obtain ⟨E, fin, he, _⟩ := metric_actual_field A 3 ho
  refine ⟨E, fin, descend106P3 A h E he, ?_⟩
  intro σ
  have eq := descend106P3 A h E he σ 1
  rw [map_one, ← MonoidHom.mem_ker, kernel102N3] at eq
  change (∀ x : E, σ x.val = x.val) ↔ σ ∈ metricLevelStabilizer A 3 at eq
  rw [eq]
  constructor
  · intro hs n
    exact (metric_marking_fixed A 3 n σ).mp hs
  · intro hs
    exact (metric_marking_fixed A 3 (geo12Frame A h) σ).mpr (hs (geo12Frame A h))

end Q473Plus.Cad.Fiber7
