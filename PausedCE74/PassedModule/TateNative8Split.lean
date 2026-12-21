import MetricActualField
import TateNative6Range
import TateNative4Stable

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

private theorem kernelNormalNative19 {G B : Type} [Group G] [Group B]
    (ρ : G →* B) : ρ.ker.Normal := by
  constructor
  intro x hx σ
  change ρ x = 1 at hx
  change ρ (σ * x * σ⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]

theorem splittingNative8 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
    (ho : ∀ x : ↥(division A.Points 3),
      IsOpen {σ : Field.absoluteGaloisGroup K | σ • x.val = x.val}) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧
      Module.finrank K L ≤ Nat.card ↥(division A.Points 3) ^ Nat.card ↥(division A.Points 3) ∧
      L.fixingSubgroup = (geo7Rep A (geo12Frame A h)).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
          (x : AlgebraicClosure K), x ∈ L → σ x ∈ L,
        (restrictNative7 L stable).ker = (geo7Rep A (geo12Frame A h)).ker ∧
        ∃ f : (restrictNative7 L stable).range →* Equiv.Perm (Standard A.dim),
          ∀ σ, f ((restrictNative7 L stable).rangeRestrict σ) =
            geo7Rep A (geo12Frame A h) σ := by
  letI : Finite ↥(division A.Points 3) := Finite.of_equiv _ (geo12Frame A h).toEquiv
  let J : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := metricLevelStabilizer A 3
  have hj : J = (geo7Rep A (geo12Frame A h)).ker := (kernel102N3 A h).symm
  letI : J.Normal := by
    rw [hj]
    exact kernelNormalNative19 (geo7Rep A (geo12Frame A h))
  have op : IsOpen (J : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    have eq : (metricLevelStabilizer A 3 : Set (Field.absoluteGaloisGroup K)) =
        ⋂ x : ↥(division A.Points 3), {σ : Field.absoluteGaloisGroup K | σ • x.val = x.val} := by
      ext σ
      rw [Set.mem_iInter]
      rfl
    change IsOpen (metricLevelStabilizer A 3 : Set (Field.absoluteGaloisGroup K))
    rw [eq]
    exact isOpen_iInter_of_finite ho
  let Γ : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨J, J.isClosed_of_isOpen op⟩
  let L := IntermediateField.fixedField J
  have hl : L.fixingSubgroup = J := InfiniteGalois.fixingSubgroup_fixedField Γ
  have fixed : ∀ x : AlgebraicClosure K, x ∈ L ↔ ∀ σ ∈ J, σ x = x := by
    intro x
    change (∀ σ : J, σ.val x = x) ↔ _
    exact ⟨fun hx σ hσ => hx ⟨σ, hσ⟩, fun hx σ => hx σ.val σ.property⟩
  let stable := fixedStableNative4 L J fixed
  exact ⟨L, metric_fixed_finite Γ op,
    (metric_fixed_degree Γ).le.trans (metric_level_index A 3).2, hl.trans hj,
    stable, restrictFrameNative6 A h L stable hl, actualRangeNative6 A h L stable hl⟩

end Q473Plus.Cad.Fiber7


