import TateGeo4

namespace Q473Plus.Cad.Fiber7
open Q473Plus.Cad.LevelThree Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473.PrimeBridge Q473Plus.Effect.RankTables Q473.ITateProd Q473.Variety

variable {M : Type*} [AddCommGroup M] {g : ℕ}

noncomputable def change80F3 (e f : threePoints M ≃+ Standard g) :
    Standard g ≃ₗ[ZMod 3] Standard g := by
  letI := threeModule M
  exact (threeMarking f).trans (threeMarking e).symm

theorem change80F3_apply (e f : threePoints M ≃+ Standard g) (x : Standard g) :
    change80F3 e f x = e (f.symm x) := rfl

theorem transitive80F3 (e f : threePoints M ≃+ Standard g) :
    ∃! u : Standard g ≃ₗ[ZMod 3] Standard g, ∀ x, e.symm (u x) = f.symm x := by
  refine ⟨change80F3 e f, fun x => e.symm_apply_apply (f.symm x), ?_⟩
  intro u hu
  apply LinearEquiv.ext
  intro x
  apply e.symm.injective
  exact (hu x).trans (e.symm_apply_apply (f.symm x)).symm

theorem free80F3 (e : threePoints M ≃+ Standard g)
    (u : Standard g ≃ₗ[ZMod 3] Standard g) (h : ∀ x, e.symm (u x) = e.symm x) :
    u = LinearEquiv.refl (ZMod 3) (Standard g) := by
  apply LinearEquiv.ext
  intro x
  exact e.symm.injective (h x)

theorem actual80F3 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
    (f : ↥(threePoints ↥(primary 3 A.Points)) ≃+ Standard A.dim) :
    ∃! u : Standard A.dim ≃ₗ[ZMod 3] Standard A.dim,
      ∀ x, (threeStandardEquiv A h).symm (u x) = f.symm x :=
  transitive80F3 (threeStandardEquiv A h) f

end Q473Plus.Cad.Fiber7
