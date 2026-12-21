import TateNative6Restrict
namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem rangeFrameNative6 {G B X : Type} [Group G] [Group B]
    (q : G →* B) (ρ : G →* Equiv.Perm X) (hk : q.ker ≤ ρ.ker) :
    ∃ f : q.range →* Equiv.Perm X, ∀ σ, f (q.rangeRestrict σ) = ρ σ := by
  classical
  let lift : q.range → G := fun b => Classical.choose b.property
  have hl (b : q.range) : q (lift b) = b.val := Classical.choose_spec b.property
  have he (x y : G) (h : q x = q y) : ρ x = ρ y := by
    have hm : x⁻¹ * y ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have hr := hk hm
    rw [MonoidHom.mem_ker, map_mul, map_inv] at hr
    exact inv_mul_eq_one.mp hr
  refine ⟨{ toFun := fun b => ρ (lift b)
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · exact (he (lift 1) 1 ((hl 1).trans (map_one q).symm)).trans (map_one ρ)
  · intro b c
    refine (he (lift (b*c)) (lift b * lift c) ?_).trans (map_mul ρ _ _)
    rw [hl, map_mul, hl, hl]
    <;> rfl
  · intro σ
    exact he (lift (q.rangeRestrict σ)) σ (hl _)

theorem actualRangeNative6 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
    (L : IntermediateField K (AlgebraicClosure K))
    (stable : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (x : AlgebraicClosure K), x ∈ L → σ x ∈ L)
    (hL : L.fixingSubgroup = (metricLevelStabilizer A 3 :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    ∃ f : (restrictNative7 L stable).range →* Equiv.Perm (Standard A.dim),
      ∀ σ, f ((restrictNative7 L stable).rangeRestrict σ) =
        geo7Rep A (geo12Frame A h) σ :=
  rangeFrameNative6 (restrictNative7 L stable) (geo7Rep A (geo12Frame A h))
    (restrictFrameNative6 A h L stable hL).le

end Q473Plus.Cad.Fiber7
