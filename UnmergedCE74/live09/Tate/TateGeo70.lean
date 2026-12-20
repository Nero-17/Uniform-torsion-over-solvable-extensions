import TateGeo17

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A B : AbelianVariety K)
    (h : GeometricUniformisation)
    (e : ↥(division A.Points 3) ≃+ ↥(division B.Points 3))

noncomputable def geo70Change : Standard A.dim ≃+ Standard B.dim :=
  ((geo12Frame A h).trans e).trans (geo12Frame B h).symm

theorem geo70Frame (v : Standard A.dim) :
    geo12Frame B h (geo70Change A B h e v) = e (geo12Frame A h v) :=
  (geo12Frame B h).apply_symm_apply _

theorem geo70Transfer (σ : Field.absoluteGaloisGroup K)
    (he : ∀ x, e (geo7Point A σ x) = geo7Point B σ (e x)) (v : Standard A.dim) :
    geo70Change A B h e (geo7Rep A (geo12Frame A h) σ v) =
      geo7Rep B (geo12Frame B h) σ (geo70Change A B h e v) := by
  have point (C : AbelianVariety K) (w : Standard C.dim) :
      geo12Frame C h (geo7Rep C (geo12Frame C h) σ w) =
        geo7Point C σ (geo12Frame C h w) :=
    Subtype.ext (geo7_apply C (geo12Frame C h) σ w)
  apply (geo12Frame B h).injective
  rw [geo70Frame, point, point, geo70Frame, he]

theorem geo70LinearTransfer (σ : Field.absoluteGaloisGroup K)
    (he : ∀ x, e (geo7Point A σ x) = geo7Point B σ (e x)) (v : Standard A.dim) :
    letI := threeModule ↥(primary 3 A.Points)
    letI := threeModule ↥(primary 3 B.Points)
    geo70Change A B h e
      (levelThreeMarkedRepresentation (geometricThreeRep A) (actualThreeMarking A h) σ v) =
      levelThreeMarkedRepresentation (geometricThreeRep B) (actualThreeMarking B h) σ
        (geo70Change A B h e v) := by
  have ht := geo70Transfer A B h e σ he v
  rw [geo17_conjugate A h σ, geo17_conjugate B h σ] at ht
  exact ht

end Q473Plus.Cad.Fiber7
