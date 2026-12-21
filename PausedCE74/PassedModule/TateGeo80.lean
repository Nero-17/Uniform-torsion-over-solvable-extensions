import TateGeo59

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h h' h'' : GeometricUniformisation)

/-- Both markings send the same tower to the same point of A[3]. -/
theorem geo80Point (x : geometricTate A 3) :
    geo12Frame A h (geo25Coordinates A h x) =
      threePrimaryDivisionEquiv A.Points
        (reduceTowerThree ℤ_[3] (primary 3 A.Points) x) := by
  letI := threeModule ↥(primary 3 A.Points)
  exact congrArg (threePrimaryDivisionEquiv A.Points)
    ((actualThreeMarking A h).apply_symm_apply
      (reduceTowerThree ℤ_[3] (primary 3 A.Points) x))

noncomputable def geo80Change : Standard A.dim ≃+ Standard A.dim :=
  (geo12Frame A h).trans (geo12Frame A h').symm

theorem geo80Coordinates (x : geometricTate A 3) :
    geo80Change A h h' (geo25Coordinates A h x) = geo25Coordinates A h' x := by
  apply (geo12Frame A h').injective
  unfold geo80Change
  exact ((geo12Frame A h').apply_symm_apply (geo12Frame A h (geo25Coordinates A h x))).trans
    ((geo80Point A h x).trans (geo80Point A h' x).symm)

theorem geo80Chain (w : Standard A.dim) :
    geo80Change A h' h'' (geo80Change A h h' w) = geo80Change A h h'' w := by
  obtain ⟨x, rfl⟩ := geo25Coordinates_surjective A h w
  exact (congrArg (geo80Change A h' h'') (geo80Coordinates A h h' x)).trans
    ((geo80Coordinates A h' h'' x).trans (geo80Coordinates A h h'' x).symm)

theorem geo80Natural (σ : Field.absoluteGaloisGroup K) (w : Standard A.dim) :
    geo80Change A h h' (geo7Rep A (geo12Frame A h) σ w) =
      geo7Rep A (geo12Frame A h') σ (geo80Change A h h' w) := by
  obtain ⟨x, rfl⟩ := geo25Coordinates_surjective A h w
  rw [← geo59CoordinateAction, geo80Coordinates, geo80Coordinates, geo59CoordinateAction]

theorem geo80Fixed (H : Subgroup (Field.absoluteGaloisGroup K)) (w : Standard A.dim) :
    (∀ σ ∈ H, geo7Rep A (geo12Frame A h) σ w = w) ↔
      (∀ σ ∈ H, geo7Rep A (geo12Frame A h') σ (geo80Change A h h' w) =
        geo80Change A h h' w) := by
  refine forall_congr' fun σ => forall_congr' fun _ => ?_
  rw [← geo80Natural, (geo80Change A h h').injective.eq_iff]

end Q473Plus.Cad.LevelThree


