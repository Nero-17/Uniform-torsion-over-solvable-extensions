import TateNative8Actual
namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem faithfulRangeNative9 {G B X : Type*} [Group G] [Group B]
    (q : G →* B) (ρ : G →* Equiv.Perm X)
    (hk : q.ker = ρ.ker) (f : q.range →* Equiv.Perm X)
    (hf : ∀ σ, f (q.rangeRestrict σ) = ρ σ) :
    Function.Injective f ∧ f.range = ρ.range := by
  constructor
  · intro x y hxy
    obtain ⟨σ, hσ⟩ := x.property
    obtain ⟨τ, hτ⟩ := y.property
    have ex : q.rangeRestrict σ = x := Subtype.ext hσ
    have ey : q.rangeRestrict τ = y := Subtype.ext hτ
    rw [← ex, ← ey, hf, hf] at hxy
    have hm : σ⁻¹ * τ ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hm
    exact Subtype.ext (hσ.symm.trans (hm.trans hτ))
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨σ, hσ⟩ := x.property
      have ex : q.rangeRestrict σ = x := Subtype.ext hσ
      exact ⟨σ, (hf σ).symm.trans (congrArg f ex)⟩
    · rintro _ ⟨σ, rfl⟩
      exact ⟨q.rangeRestrict σ, hf σ⟩
theorem faithfulSplittingNative9 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
 :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧
      Module.finrank K L ≤ Nat.card ↥(division A.Points 3) ^ Nat.card ↥(division A.Points 3) ∧
      L.fixingSubgroup = (geo7Rep A (geo12Frame A h)).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
          (x : AlgebraicClosure K), x ∈ L → σ x ∈ L,
        (restrictNative7 L stable).ker = (geo7Rep A (geo12Frame A h)).ker ∧
        ∃ f : (restrictNative7 L stable).range →* Equiv.Perm (Standard A.dim),
          Function.Injective f ∧ f.range = (geo7Rep A (geo12Frame A h)).range ∧ ∀ σ, f ((restrictNative7 L stable).rangeRestrict σ) =
            geo7Rep A (geo12Frame A h) σ := by
  obtain ⟨L, fin, bound, fixed, stable, hk, f, hf⟩ := actualSplittingNative8 A h
  obtain ⟨inj, image⟩ := faithfulRangeNative9 (restrictNative7 L stable)
    (geo7Rep A (geo12Frame A h)) hk f hf
  exact ⟨L, fin, bound, fixed, stable, hk, f, inj, image, hf⟩

end Q473Plus.Cad.Fiber7
