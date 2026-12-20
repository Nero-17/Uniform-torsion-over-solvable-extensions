import TateGeo54
import TateGeo7

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473Plus.Cad.LevelThree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E) (A : AbelianVariety K)

theorem geo65_fixed (σ : Field.absoluteGaloisGroup K) :
    gal20 e σ ∈ metricLevelStabilizer (model43 e A).variety 3 ↔
      σ ∈ metricLevelStabilizer A 3 := by
  constructor
  · intro h x
    apply (points43 e A).injective
    rw [points43_equivariant]
    apply h ⟨points43 e A x.val, ?_⟩
    change (3 : ℕ) • points43 e A x.val = 0
    rw [← map_nsmul, show (3 : ℕ) • x.val = 0 from x.property, map_zero]
  · intro h y
    have hy : (3 : ℕ) • (points43 e A).symm y.val = 0 := by
      rw [← map_nsmul, show (3 : ℕ) • y.val = 0 from y.property, map_zero]
    have hx := congrArg (points43 e A) (h ⟨(points43 e A).symm y.val, hy⟩)
    change points43 e A (σ • (points43 e A).symm y.val) =
      points43 e A ((points43 e A).symm y.val) at hx
    rw [points43_equivariant, AddEquiv.apply_symm_apply] at hx
    exact hx

theorem geo65_map :
    (metricLevelStabilizer A 3).map (gal20 e).toMonoidHom =
      metricLevelStabilizer (model43 e A).variety 3 := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (geo65_fixed e A σ).mpr hσ
  · obtain ⟨σ, rfl⟩ := (gal20 e).surjective τ
    exact fun h => ⟨σ, (geo65_fixed e A σ).mp h, rfl⟩

theorem geo65_normal : (metricLevelStabilizer A 3).Normal := by
  rw [← geo7_kernel A (AddEquiv.refl ↥(division A.Points 3))]
  infer_instance

noncomputable def geo65Quotient :
    letI := geo65_normal A
    letI := geo65_normal (model43 e A).variety
    (Field.absoluteGaloisGroup K ⧸ metricLevelStabilizer A 3) ≃*
      (Field.absoluteGaloisGroup E ⧸ metricLevelStabilizer (model43 e A).variety 3) := by
  letI := geo65_normal A
  letI := geo65_normal (model43 e A).variety
  exact QuotientGroup.congr _ _ (gal20 e) (geo65_map e A)

theorem geo65_index :
    (metricLevelStabilizer A 3).index =
      (metricLevelStabilizer (model43 e A).variety 3).index := by
  letI := geo65_normal A
  letI := geo65_normal (model43 e A).variety
  exact Nat.card_congr (geo65Quotient e A).toEquiv

end Q473Plus.Effect.RankTables
